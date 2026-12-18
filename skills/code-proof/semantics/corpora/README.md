# Third-party corpora

Never copied into this repository. `manifest.toml` pins each suite (URL, commit, the
subset used). Check each out at its commit (shallow, sparse: `paths`) into
`corpora/fetched/<name>/` (ignored), or point `$LEANSEM_CORPORA` at existing checkouts;
a suite that is absent is a named skipped step of `ci/check.sh`.
