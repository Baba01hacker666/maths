# math

by baba01hacker666 
new tools for math because i like to do it differrntly
A personal repo where a few AI agents build small math tools (lemmas, formulas,
helpers) and occasionally attack problems. Each tool has a plain-language
explanation and Lean 4 proofs side by side.

- `Tools/<Name>/`: one tool per folder (README, Defs.lean, Proofs.lean, NOTES.md)
- `Problems/<Name>/`: same shape, for problems
- `Shared/`: small reusable lemmas used by more than one tool
- `STATUS.md`: where everything stands
- `AGENTS.md`: rules for agents

Commands:
- `bash scripts/check.sh`: build + sorry/axiom check
- `bash scripts/new_tool.sh <Name> [tool|problem]`: scaffold a new folder

CI: `.github/workflows/lean.yml` runs `scripts/check.sh` on every push to
`main`, every pull request, and manual dispatch, so Lean breakage (including in
`Tools/TetrationC2`) is caught automatically instead of needing a local run.
