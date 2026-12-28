# Before the “I” · До появления Я

**Aleksey Salkutsan · Алексей Салкуцан** · [ORCID](https://orcid.org/0009-0006-8717-0492) · v1.0.0 · 2026-12-28

[Zenodo · v1.0.0](https://doi.org/10.5281/zenodo.25729437) · [All versions / Все версии](https://doi.org/10.5281/zenodo.25729436)

[English reader](https://chertogi-razuma-research.kernelpanic888.chatgpt.site/readers/before-i/en/) · [Русский ридер](https://chertogi-razuma-research.kernelpanic888.chatgpt.site/readers/before-i/) · [GitHub release](https://github.com/kernelpanic888/before-the-i/releases/tag/v1.0.0)

Can a system detect an effect of its own activity before it can attribute a specific signal to itself? Eight chapters follow a survey boat from the loss of a single observation to a question about experimental control. The essay covers OD-01 through OD-02.16. The reproducibility package covers the final model, OD-02.16.

Open [reader/en/index.html](reader/en/index.html) locally in a browser. Change the unavailable signal and the internal memory limit in the last chapter. The experiment works offline. Links to the broader research collection require internet access.

Under matched, repeatable trials, three distinct pairs of responses cannot be explained by two internal states alone if the exterior stays fixed. No particular signal has to be present in every possible triple. Two bits remove this particular obstruction. The conclusion depends on the specified boundary, the completeness of the memory bound and the ability to reproduce alternatives. It does not establish consciousness.

## Проверка и границы результата

Откройте [reader/index.html](reader/index.html) без подключения к сети. В последней главе исключите один сигнал и измените объём памяти. При одном бите хотя бы одно доступное различение должно оставить внешний след. При двух битах таблица допускает полностью внутреннее объяснение. Сопоставимость проб, воспроизводимость и ограничение всей внутренней памяти заданы в модели. Возникновение субъективного опыта остаётся открытым вопросом.

Ридер охватывает ОД-01 — ОД-02.16. В архив включена формальная проверка ОД-02.16. [Подробности модели](od-02-16/README.md).

## Reproduce OD-02.16 / Воспроизведение

Lean 4.31.0-rc1, Python 3.10+, Node.js 18+. Use the toolchain in od-02-16/lean-toolchain.

```sh
cd od-02-16
bash verify.sh
```

[Audit](od-02-16/Audit.lean) · [Verification log](od-02-16/verification.log) · [Original interactive model in Russian](od-02-16/index.html)

The audit contains 74 statements including examples and auxiliary lemmas. Lean and Python agree on 26,286 checks. The browser checks in verify.sh cover the original OD-02.16 model. The essay presents a smaller illustration of the four-signal case.

Research and questions by Aleksey Salkutsan. Lina (AI assistant) contributed to modelling, formalization, preparation of the bilingual reader and the AI-generated cover.

© 2026 Aleksey Salkutsan. All rights reserved.

![Before the “I”](cover.jpg)
