# ConciseIPRA executable artifacts

Back to [ConciseIPRA README](../README.md).

This directory holds the executable artifacts of 192 delivered research packages exploring minimal complete proof checkers for theories bi-interpretable with iPRA. Each subdirectory corresponds to one package and contains its Python proof checkers, JSON certificates, fixtures, tests, and measurement evidence.

## What is kept here

- **Kept:** Python proof checkers, certificates, test suites, measurement scripts, and `CLAIMS.json` / package `README.md` files (where shipped).
- **Merged elsewhere:** The packages' written mathematical reports are deduplicated and merged into the unified article in [`../docs/Article/`](../docs/Article/README.md) ([`concise_ipra.pdf`](../docs/Article/concise_ipra.pdf)).
- **Omitted:** Frozen copies of other packages' sources, superseded matched controls, nested ZIPs, and checksum manifests.

## Size coordinates

Each package measures a *complete standalone proof checker*: one Python module reading a JSON certificate and accepting exactly the theorems of the presented calculus. Coordinates are significant tokens, AST nodes, and UTF-8 bytes after `ast.unparse` normalization (CPython 3.12.14); gzip sizes are informational only. Each package's own `README.md` and `CLAIMS.json` are authoritative for its claims and limits.

## Catalogs

- [`PACKAGES.md`](PACKAGES.md) — summary tables of packages on the native scalar core and on other arithmetic bases, with contributions and reported checker sizes.
- [`INTAKE.md`](INTAKE.md) — chronological intake record of delivered archives, kept vs. discarded packages, and omitted files.
