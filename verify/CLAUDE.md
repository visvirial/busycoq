
- Rocq 8.20。ビルドは `coqc -Q . BusyCoq -Q ./BigInt BigInt <file>.v` で1ファイルずつ
- `make` 全体や既存ファイルの変更・リファクタリングは禁止
- 新しい証明は `<TM表記>.v` として追加。BB(6)用は `From BusyCoq Require Import Individual62.` で始める
- 手本：Example.v と、似た挙動のマシンの既存証明
- Admitted / admit / Axiom は使わない。最後に `Print Assumptions` で確認する

