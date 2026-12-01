# Working in this repository

Work only on the requested scope. Keep changes small, clear, and reviewable.

Read [ARCHITECTURE.md](ARCHITECTURE.md) before changing dependencies or proof
boundaries. It defines the required invariants and validation gates.
The [README](README.md) is the entry point; the blueprint owns mathematical
exposition.

Preserve public declaration names and every blueprint `\lean{}` target; explain
any statement change in the PR. Keep zero `sorry`, zero `admit`, zero custom
axioms, and zero `native_decide` outside `GarrabrantPakCatalanTests`.

Run `lake build`, `lake --wfail test`, `lake lint`, and `./scripts/policy.sh`
sequentially, followed by the blueprint checks in [ARCHITECTURE.md](ARCHITECTURE.md)
(or `./scripts/verify_all.sh`).
Keep CI on GitHub-hosted Ubuntu runners. Verify Lean import spelling against
exact tracked filenames, even on case-insensitive systems.

Do not merge PRs or push to `main` without user authorization.
