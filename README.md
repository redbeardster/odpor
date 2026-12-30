# opdr

Бессостоятельный проверщик моделей. Он перебирает чередования параллельной программы при последовательной согласованности и x86-TSO, с мьютексами, CAS и sleep sets.

## Запуск

```bash
cargo test
cargo run
cargo run -- --outcomes
cargo run -- check program.opdr
make -C ocaml compare
cargo run --release --bin zcheck
make -C z compare
isabelle build -D formal
make theory-pdfs
cargo run --release --bin zgen
cargo run --release --bin zrun
cargo run --release --bin binlift -- program -o program.opdr --check
make lift
make verify
```

Сборка `formal` заново записывает `docs/z/opdr.zed`: спецификационный слой Isabelle и исполнимые поиски `code_search` и `tso_code_search` печатаются в Z, где `nat` становится `ℕ`, а `int` становится `ℤ`. `zcheck` исполняет шаг из этой Z-записи. `make -C z compare` сверяет его завершённые наблюдения с выгрузкой OCaml. `zgen` читает ту же Z-запись и печатает `src/generated/opdr.rs`. `zrun` запускает порождённый поиск на контрольных программах.

Проверка описана в `docs/verification.md`. `isabelle build -D formal` проверяет доказательства покрытия, классов Мазуркевича, инвариантов спинлока и уточнение цикла проверщика: `checker_search` совпадает с `cover_search`, а `tso_checker_search` совпадает с `tso_cover_search`. В каждой теории перед определениями и утверждениями есть русские пояснения их сути и назначения. `make theory-pdfs` печатает PDF каждой теории и общий PDF сессии в `docs/isabelle/theories/`: код Isabelle набран Minion Pro, комментарии — Charis SIL. `make -C z compare` сверяет исполнимый шаг. `make verify` дополнительно сверяет завершённые наблюдения проверщика на Rust с исчерпывающим обходом, проверяет наблюдаемые следствия этих теорем на контрольных программах, сравнивает собранный двоичный файл с исполнимой записью формального цикла, сверяет порождённый из Z проверщик с `opdr --outcomes` и поднимает отладочные бинарники C, Go, Rust и файлы `.class` в программы `.opdr`.

`cargo run` печатает два демонстрационных прогона. `--outcomes` печатает завершённые наблюдения контрольных программ. `check` читает программу из файла.

## Формат программы

```text
model sc
vars 1
regs 1
mutexes 0
max_steps 8
thread
read 0 0
wra 0 0 1
end
thread
read 0 0
wra 0 0 1
end
require mem 0 2
```

`model` принимает `sc` или `tso`. Операции: `read`, `wc`, `wra`, `cas`, `lock`, `unlock`, `jz`, `fence`. Строка `require mem VAR VALUE` или `require reg PROC REG VALUE` задаёт инвариант завершённого состояния. Комментарий начинается с `#`.

Код выхода `check`: `0`, если поиск завершился без нарушения, взаимной блокировки и отсечения; `1`, если найдено нарушение, взаимная блокировка или сработала граница; `2`, если файл или программа некорректны.

## Границы поиска

Индекс переменной, регистра или мьютекса вне объявленного размера отклоняется до поиска. Значения — неограниченные целые, как `int` в модели Isabelle. Гонка следует тому же конфликту, что и формальная модель: `Unlock` конфликтует с операциями того же мьютекса.

Обход итеративный, поэтому предел `max_steps` ограничен памятью. Любой конечный предел неполон для спинлока: его завершённые исполнения неограничены.

## Анализ бинарного файла

`binlift` читает ELF x86-64 или файл `.class` и печатает программу `.opdr`. Для C нужна сборка `gcc -g -O0`. Для Go нужна сборка `go build -gcflags='all=-N -l'`. Для Rust нужна сборка `rustc -g -C opt-level=0`. Для Java нужна сборка `javac -g`. Для ELF нужны `.symtab` и DWARF. Глобальные целые, `AtomicI64`, `volatile long` и `AtomicLong` становятся ячейками, мьютексы C, `sync.Mutex`, `std::sync::Mutex` и мониторы `synchronized` — мьютексами проверщика. Потоки C берутся из `pthread_create`, горутины — из `runtime.newproc`, потоки Rust — из `thread::spawn`, потоки Java — из `Thread` со ссылкой на метод. Распознаются загрузки и записи, блокировки, CAS и ветвления по нулю. Свойство и `max_steps` в бинарнике отсутствуют: их задаёт файл `.props` рядом с бинарником или флаги `--model`, `--max-steps` и `--require-mem`.

```bash
gcc -g -O0 -pthread -o racy_increment examples/bin/racy_increment.c
go build -gcflags='all=-N -l' -o racy_increment_go examples/go/racy_increment.go
rustc -g -C opt-level=0 -o racy_increment_rust examples/rust/racy_increment.rs
javac -g -d /tmp examples/java/racy_increment.java
cargo run --release --bin binlift -- racy_increment -o racy_increment.opdr --check
make lift
```

`make lift` собирает контрольные программы из `examples/bin`, `examples/go`, `examples/rust` и `examples/java`, поднимает их и сверяет строки `CASE` с контрольными случаями проверщика. Для store buffering TSO сверка смотрит наблюдение, где оба чтения дают ноль: строка `require` умеет требовать равенство и не умеет запрещать пару значений. Подъём рассчитан на узкий фрагмент без оптимизации, близкий к языку проверщика. Для Rust этот фрагмент — `AtomicI64` с `SeqCst` и `Mutex<()>`. Для Java этот фрагмент — `volatile long`, `synchronized` и `AtomicLong`; проверка идёт в модели SC, потому что `volatile` и мониторы дают более сильный порядок, чем обычные поля Java. Подробный отчёт о техниках, ограничениях и применимости находится в `docs/lift-report.md`.
