# Выгрузка спецификации в Z

Теория `formal/Codegen_Z.thy` добавляет цель `Z` к кодогенератору Isabelle 2025.
`formal/Opdr_Export_Z.thy` печатает спецификационный слой проверщика в `docs/z/opdr.zed`.

```bash
isabelle build -D formal
```

В порождённой записи `nat` печатается как `ℕ`, `int` как `ℤ`. Записи состояния
становятся схемами `STATE`, `TSOSTATE` и `PROGRAM`. Доказательства покрытия
остаются в Isabelle и в Z не выгружаются.

`cargo run --release --bin zcheck` исполняет уравнения из `docs/z/opdr.zed`
и перебирает те же контрольные программы, что и эталон OCaml. Сверка:

```bash
make -C z compare
```

Та же запись содержит исполнимые поиски `code_search` и `tso_code_search`.
`zgen` переводит уравнения Z в функции Rust над небольшим исполнителем значений:
числа, списки, конструкторы, функции, `case` и `let`. Порождённый модуль
лежит в `src/generated/opdr.rs`. `zrun` строит контрольные программы, вызывает
порождённый поиск и печатает те же строки `CASE` и `OBS`, что и `opdr --outcomes`.

```bash
cargo run --release --bin zgen
cargo run --release --bin zrun
make synth
```

Совпадение на контрольных программах проверяет этот конкретный синтез.
Компилятор `rustc` остаётся доверенным шагом.
