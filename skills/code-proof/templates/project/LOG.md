# LOG

Add events through `scripts/log.sh . KIND TEXT`: entries look like `YYYY-MM-DD HH:MM [kind] text` and must carry the real time from the clock. The permitted kinds are exactly start, milestone, finding, divergence, checkpoint, decision, blocked, end. Cite the relevant revision, command, and outcome, and mark checks clearly as passed, failed, skipped, or pending. Describe timeouts and resource kills as incomplete checks rather than successful evidence. For status information covering scoped counts, jobs, and recent events, invoke `<skill>/scripts/status.sh .`.
