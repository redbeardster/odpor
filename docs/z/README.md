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
