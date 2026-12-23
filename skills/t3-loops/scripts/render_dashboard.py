#!/usr/bin/env python3
"""Render a T3 Code Loops monitoring dashboard as self-contained HTML.

Reads a JSON snapshot from --input (or stdin) and writes HTML ready for
T3 Code's html_preview / html_render tools (using only T3 theme CSS variables).
"""

from __future__ import annotations

import argparse
import html
import json
import sys
from pathlib import Path
from typing import Any


RESULT_META = {
    "ok": ("OK", "badge-success"),
    "changed": ("CHANGED", "badge-info"),
    "blocked": ("BLOCKED", "badge-warning"),
    "failed": ("FAILED", "badge-destructive"),
    "running": ("RUNNING", "badge-accent"),
    "waiting": ("WAITING", "badge-warning"),
    "paused": ("PAUSED", "badge-muted"),
    "idle": ("IDLE", "badge-muted"),
}


def esc(value: Any, fallback: str = "-") -> str:
    if value is None or value == "":
        return html.escape(fallback)
    return html.escape(str(value))


def normalize_result(raw: Any) -> str:
    if not raw:
        return "idle"
    key = str(raw).strip().lower()
    if key in RESULT_META:
        return key
    if key in ("completed", "done", "success"):
        return "ok"
    if key in ("error", "crashed"):
        return "failed"
    return "idle"


def render_badge(result_key: str, custom_label: str | None = None) -> str:
    key = normalize_result(result_key)
    label, cls = RESULT_META.get(key, ("IDLE", "badge-muted"))
    text = esc(custom_label if custom_label is not None else label)
    return f'<span class="badge {cls}">{text}</span>'


def is_attention_run(run: dict[str, Any]) -> bool:
    res = normalize_result(run.get("result") or run.get("status"))
    if res in ("failed", "blocked", "waiting"):
        return True
    if run.get("waitingForInput"):
        return True
    if res == "changed" and not run.get("settled", False):
        return True
    if int(run.get("openPrCount") or 0) > 0 and not run.get("settled", False):
        return True
    return False


def build_html(data: dict[str, Any]) -> str:
    generated_at = esc(data.get("generatedAt"), "")
    projects_scanned = data.get("projectsScanned") or []
    schedules: list[dict[str, Any]] = data.get("schedules") or []
    recent_runs: list[dict[str, Any]] = data.get("recentRuns") or []
    blueprints: list[dict[str, Any]] = data.get("recommendedBlueprints") or []

    active_count = sum(1 for s in schedules if s.get("enabled", True))
    paused_count = len(schedules) - active_count
    attention_runs = [r for r in recent_runs if is_attention_run(r)]
    open_prs = sum(int(r.get("openPrCount") or 0) for r in recent_runs)
    if open_prs == 0:
        open_prs = sum(int(s.get("openPrCount") or 0) for s in schedules)
    settled_ok = sum(
        1
        for r in recent_runs
        if r.get("settled", False) and normalize_result(r.get("result") or r.get("status")) == "ok"
    )

    projects_line = ", ".join(esc(p) for p in projects_scanned) if projects_scanned else "All active projects"

    # Needs attention section
    attention_html = ""
    if attention_runs:
        items = []
        for run in attention_runs:
            res = normalize_result(run.get("result") or run.get("status"))
            surface_cls = "alert-destructive" if res == "failed" else "alert-warning"
            pr_pill = ""
            if int(run.get("openPrCount") or 0) > 0:
                pr_pill = f'<span class="pill">PR {int(run["openPrCount"])}</span>'
            wait_pill = '<span class="pill">Input needed</span>' if run.get("waitingForInput") else ""
            items.append(
                f"""
                <div class="alert-item {surface_cls}">
                  <div class="alert-top">
                    <div class="alert-title-row">
                      {render_badge(res)}
                      <span class="item-title">{esc(run.get("title"))}</span>
                    </div>
                    <div class="meta-pills">
                      <span class="pill">{esc(run.get("project"))}</span>
                      {pr_pill}{wait_pill}
                      <span class="muted-time">{esc(run.get("updatedAt"), "")}</span>
                    </div>
                  </div>
                  <div class="item-summary">{esc(run.get("summary"), "Check thread for details.")}</div>
                </div>
                """
            )
        attention_html = f"""
        <section class="section">
          <div class="section-header">
            <h2 class="section-title">Needs Attention ({len(attention_runs)})</h2>
          </div>
          <div class="stack">{''.join(items)}</div>
        </section>
        """

    # Scheduled loops table or empty state
    if schedules:
        rows = []
        for sched in schedules:
            enabled = bool(sched.get("enabled", True))
            state_attr = "active" if enabled else "paused"
            last_res = normalize_result(sched.get("lastResult") if enabled else "paused")
            if enabled and last_res in ("failed", "blocked", "waiting"):
                state_attr = "attention"
            trigger_type = esc(sched.get("triggerType"), "schedule")
            cadence = esc(sched.get("cadence"), "-")
            next_run = esc(sched.get("nextRunAt"), "Paused" if not enabled else "-")
            pr_count = int(sched.get("openPrCount") or 0)
            pr_text = f'<span class="pill">PR {pr_count}</span>' if pr_count > 0 else '<span class="muted">-</span>'
            status_badge = render_badge("ok", "ON") if enabled else render_badge("paused", "OFF")
            last_badge = render_badge(sched.get("lastResult") or "idle")
            rows.append(
                f"""
                <tr data-state="{state_attr}" data-enabled="{'true' if enabled else 'false'}">
                  <td>
                    <div class="cell-title">{esc(sched.get("title"))}</div>
                    <div class="cell-sub">{esc(sched.get("project"))}</div>
                  </td>
                  <td>
                    <span class="mono-chip">{trigger_type}</span>
                    <div class="cell-sub">{cadence}</div>
                  </td>
                  <td>{status_badge}</td>
                  <td>
                    {last_badge}
                    <div class="cell-sub">{esc(sched.get("lastSummary"), "")}</div>
                  </td>
                  <td class="mono-cell">{next_run}</td>
                  <td>{pr_text}</td>
                </tr>
                """
            )
        filter_bar = """
        <div class="filter-bar" role="group" aria-label="Filter loops">
          <button type="button" class="filter-btn is-active" data-filter="all">All</button>
          <button type="button" class="filter-btn" data-filter="active">Active</button>
          <button type="button" class="filter-btn" data-filter="paused">Paused</button>
          <button type="button" class="filter-btn" data-filter="attention">Attention</button>
        </div>
        """
        schedules_html = f"""
        <section class="section">
          <div class="section-header">
            <h2 class="section-title">Scheduled Loops ({len(schedules)})</h2>
            {filter_bar}
          </div>
          <div class="card table-card">
            <div class="table-wrap">
              <table>
                <thead>
                  <tr>
                    <th>Loop / Project</th>
                    <th>Trigger</th>
                    <th>State</th>
                    <th>Last Run</th>
                    <th>Next Run</th>
                    <th>PR</th>
                  </tr>
                </thead>
                <tbody id="loop-rows">
                  {''.join(rows)}
                </tbody>
              </table>
            </div>
          </div>
        </section>
        """
    else:
        schedules_html = """
        <section class="section">
          <div class="section-header">
            <h2 class="section-title">Scheduled Loops (0)</h2>
          </div>
          <div class="card empty-card">
            <div class="empty-title">No active schedules registered yet</div>
            <div class="empty-sub">Create a loop in any T3 thread ("루프 만들어줘") and it will appear here automatically from live T3 state.</div>
          </div>
        </section>
        """

    # Recent runs section
    recent_html = ""
    if recent_runs:
        run_rows = []
        for run in recent_runs[:12]:
            res = normalize_result(run.get("result") or run.get("status"))
            settled = bool(run.get("settled", False))
            inbox_pill = '<span class="pill pill-muted">Settled</span>' if settled else '<span class="pill pill-active">Inbox</span>'
            pr_count = int(run.get("openPrCount") or 0)
            pr_pill = f'<span class="pill">PR {pr_count}</span>' if pr_count > 0 else ""
            run_rows.append(
                f"""
                <div class="run-row">
                  <div class="run-left">
                    {render_badge(res)}
                    <div class="run-text">
                      <div class="cell-title">{esc(run.get("title"))}</div>
                      <div class="cell-sub">{esc(run.get("summary"), "-")}</div>
                    </div>
                  </div>
                  <div class="run-right">
                    <span class="pill">{esc(run.get("project"))}</span>
                    {pr_pill}
                    {inbox_pill}
                    <span class="muted-time">{esc(run.get("updatedAt"), "")}</span>
                  </div>
                </div>
                """
            )
        recent_html = f"""
        <section class="section">
          <div class="section-header">
            <h2 class="section-title">Recent Loop Runs ({len(recent_runs)})</h2>
          </div>
          <div class="card runs-card">
            {''.join(run_rows)}
          </div>
        </section>
        """

    # Recommended blueprints section (shown when provided)
    blueprints_html = ""
    if blueprints:
        bp_cards = []
        for bp in blueprints:
            bp_cards.append(
                f"""
                <div class="card bp-card">
                  <div class="bp-top">
                    <span class="pill">{esc(bp.get("project"))}</span>
                    <span class="mono-chip">{esc(bp.get("trigger"))}</span>
                  </div>
                  <div class="bp-title">{esc(bp.get("title"))}</div>
                  <div class="bp-reason">{esc(bp.get("reason"))}</div>
                  <div class="bp-foot">Mode: <span class="mono-inline">{esc(bp.get("mode"))}</span></div>
                </div>
                """
            )
        blueprints_html = f"""
        <section class="section">
          <div class="section-header">
            <h2 class="section-title">Ready-to-Enable Blueprints</h2>
          </div>
          <div class="bp-grid">
            {''.join(bp_cards)}
          </div>
        </section>
        """

    meta_right = f"Updated {generated_at}" if generated_at else ""

    return f"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>T3 Loops Monitor</title>
<style>
  *, *::before, *::after {{ box-sizing: border-box; }}
  html, body {{
    margin: 0;
    padding: 0;
    font-family: var(--font-sans, -apple-system, BlinkMacSystemFont, sans-serif);
    color: var(--foreground);
    line-height: 1.45;
    -webkit-font-smoothing: antialiased;
  }}
  .root {{
    width: 100%;
    display: flex;
    flex-direction: column;
    gap: 14px;
  }}
  .meta-bar {{
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 6px 12px;
    font-size: 12px;
    color: var(--muted-foreground);
  }}
  .meta-projects {{
    display: flex;
    align-items: flex-start;
    gap: 6px;
    flex-wrap: nowrap;
  }}
  .dot-live {{
    width: 7px;
    height: 7px;
    border-radius: 999px;
    background: var(--success);
    display: inline-block;
    flex-shrink: 0;
    margin-top: 5px;
  }}
  .kpi-grid {{
    display: grid;
    grid-template-columns: repeat(4, minmax(0, 1fr));
    gap: 10px;
  }}
  .card {{
    background: var(--card);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    padding: 16px;
  }}
  .kpi-card {{
    padding: 14px 16px;
    display: flex;
    flex-direction: column;
    gap: 4px;
  }}
  .kpi-label {{
    font-size: 11px;
    color: var(--muted-foreground);
    font-weight: 500;
  }}
  .kpi-value {{
    font-size: 24px;
    font-weight: 700;
    font-family: var(--font-mono, monospace);
    letter-spacing: -0.02em;
    line-height: 1.15;
  }}
  .kpi-sub {{
    font-size: 11px;
    color: var(--muted-foreground);
  }}
  .kpi-warn .kpi-value {{ color: var(--warning); }}
  .kpi-ok .kpi-value {{ color: var(--success); }}
  .kpi-info .kpi-value {{ color: var(--info); }}

  .section {{
    display: flex;
    flex-direction: column;
    gap: 8px;
  }}
  .section-header {{
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
  }}
  .section-title {{
    margin: 0;
    font-size: 13px;
    font-weight: 600;
    color: var(--foreground);
  }}

  .stack {{
    display: flex;
    flex-direction: column;
    gap: 8px;
  }}
  .alert-item {{
    border-radius: var(--radius);
    padding: 14px 16px;
    border: 1px solid var(--border);
    display: flex;
    flex-direction: column;
    gap: 6px;
  }}
  .alert-warning {{
    background: var(--warning-surface, var(--card));
    border-color: var(--warning);
  }}
  .alert-destructive {{
    background: var(--destructive-surface, var(--card));
    border-color: var(--destructive);
  }}
  .alert-top {{
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 6px;
  }}
  .alert-title-row {{
    display: flex;
    align-items: center;
    gap: 8px;
    min-width: 0;
  }}
  .item-title {{
    font-size: 13px;
    font-weight: 600;
    color: var(--foreground);
  }}
  .item-summary {{
    font-size: 12px;
    color: var(--muted-foreground);
  }}

  .filter-bar {{
    display: flex;
    gap: 4px;
    flex-wrap: wrap;
  }}
  .filter-btn {{
    border: 1px solid var(--border);
    background: var(--secondary);
    color: var(--muted-foreground);
    border-radius: calc(var(--radius) - 2px);
    padding: 3px 9px;
    font-size: 11px;
    font-weight: 500;
    cursor: pointer;
    font-family: inherit;
  }}
  .filter-btn.is-active {{
    background: var(--primary);
    color: var(--primary-foreground);
    border-color: var(--primary);
  }}

  .table-card {{
    padding: 0;
    overflow: hidden;
  }}
  .table-wrap {{
    overflow-x: auto;
    width: 100%;
  }}
  table {{
    width: 100%;
    border-collapse: collapse;
    font-size: 12px;
    min-width: 540px;
  }}
  th {{
    text-align: left;
    font-size: 11px;
    font-weight: 600;
    color: var(--muted-foreground);
    padding: 10px 14px;
    border-bottom: 1px solid var(--border);
    background: var(--muted);
    white-space: nowrap;
  }}
  td {{
    padding: 11px 14px;
    border-bottom: 1px solid var(--border);
    vertical-align: top;
  }}
  tr:last-child td {{
    border-bottom: none;
  }}
  tr.is-hidden {{
    display: none;
  }}
  .cell-title {{
    font-weight: 600;
    color: var(--foreground);
    font-size: 12.5px;
  }}
  .cell-sub {{
    font-size: 11px;
    color: var(--muted-foreground);
    margin-top: 2px;
  }}
  .mono-cell {{
    font-family: var(--font-mono, monospace);
    font-size: 11px;
    color: var(--muted-foreground);
    white-space: nowrap;
  }}
  .mono-chip {{
    display: inline-block;
    font-family: var(--font-mono, monospace);
    font-size: 10.5px;
    padding: 1px 6px;
    border-radius: 4px;
    background: var(--code-background, var(--secondary));
    color: var(--foreground);
    border: 1px solid var(--border);
  }}
  .mono-inline {{
    font-family: var(--font-mono, monospace);
    font-size: 11px;
    color: var(--foreground);
  }}

  .badge {{
    display: inline-flex;
    align-items: center;
    padding: 2px 7px;
    border-radius: 999px;
    font-size: 10px;
    font-weight: 700;
    letter-spacing: 0.03em;
    white-space: nowrap;
  }}
  .badge-success {{ background: var(--secondary); color: var(--success); border: 1px solid var(--success); }}
  .badge-info {{ background: var(--secondary); color: var(--info); border: 1px solid var(--info); }}
  .badge-warning {{ background: var(--warning-surface, var(--secondary)); color: var(--warning); border: 1px solid var(--warning); }}
  .badge-destructive {{ background: var(--destructive-surface, var(--secondary)); color: var(--destructive); border: 1px solid var(--destructive); }}
  .badge-accent {{ background: var(--accent-surface, var(--secondary)); color: var(--accent); border: 1px solid var(--accent); }}
  .badge-muted {{ background: var(--secondary); color: var(--muted-foreground); border: 1px solid var(--border); }}

  .meta-pills {{
    display: flex;
    align-items: center;
    gap: 5px;
    flex-wrap: wrap;
  }}
  .pill {{
    display: inline-block;
    font-size: 10.5px;
    font-weight: 500;
    padding: 1px 7px;
    border-radius: 999px;
    background: var(--secondary);
    color: var(--secondary-foreground, var(--foreground));
    border: 1px solid var(--border);
    white-space: nowrap;
  }}
  .pill-muted {{
    color: var(--muted-foreground);
  }}
  .pill-active {{
    border-color: var(--info);
    color: var(--info);
  }}
  .muted {{ color: var(--muted-foreground); }}
  .muted-time {{
    font-family: var(--font-mono, monospace);
    font-size: 10.5px;
    color: var(--muted-foreground);
    white-space: nowrap;
  }}

  .empty-card {{
    display: flex;
    flex-direction: column;
    gap: 4px;
  }}
  .empty-title {{
    font-size: 13px;
    font-weight: 600;
  }}
  .empty-sub {{
    font-size: 12px;
    color: var(--muted-foreground);
  }}

  .runs-card {{
    padding: 4px 16px;
  }}
  .run-row {{
    display: flex;
    justify-content: space-between;
    align-items: flex-start;
    gap: 10px;
    padding: 10px 0;
    border-bottom: 1px solid var(--border);
  }}
  .run-row:last-child {{
    border-bottom: none;
  }}
  .run-left {{
    display: flex;
    align-items: flex-start;
    gap: 9px;
    min-width: 0;
  }}
  .run-text {{
    min-width: 0;
  }}
  .run-right {{
    display: flex;
    align-items: center;
    gap: 5px;
    flex-wrap: wrap;
    justify-content: flex-end;
    flex-shrink: 0;
  }}

  .bp-grid {{
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 10px;
  }}
  .bp-card {{
    display: flex;
    flex-direction: column;
    gap: 6px;
    padding: 14px 16px;
  }}
  .bp-top {{
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 6px;
  }}
  .bp-title {{
    font-size: 13px;
    font-weight: 600;
  }}
  .bp-reason {{
    font-size: 12px;
    color: var(--muted-foreground);
  }}
  .bp-foot {{
    font-size: 11px;
    color: var(--muted-foreground);
    margin-top: 2px;
  }}

  @media (max-width: 560px) {{
    .kpi-grid {{
      grid-template-columns: repeat(2, minmax(0, 1fr));
    }}
    .bp-grid {{
      grid-template-columns: 1fr;
    }}
    .run-row {{
      flex-direction: column;
    }}
    .run-right {{
      justify-content: flex-start;
    }}
  }}
</style>
</head>
<body>
  <div class="root">
    <div class="meta-bar">
      <div class="meta-projects">
        <span class="dot-live"></span>
        <span>Live T3 State · {projects_line}</span>
      </div>
      <span>{meta_right}</span>
    </div>

    <div class="kpi-grid">
      <div class="card kpi-card {'kpi-ok' if active_count > 0 else ''}">
        <span class="kpi-label">Active Loops</span>
        <span class="kpi-value">{active_count}</span>
        <span class="kpi-sub">{paused_count} paused</span>
      </div>
      <div class="card kpi-card {'kpi-warn' if len(attention_runs) > 0 else ''}">
        <span class="kpi-label">Needs Attention</span>
        <span class="kpi-value">{len(attention_runs)}</span>
        <span class="kpi-sub">failed / blocked / inbox</span>
      </div>
      <div class="card kpi-card {'kpi-info' if open_prs > 0 else ''}">
        <span class="kpi-label">Open Loop PRs</span>
        <span class="kpi-value">{open_prs}</span>
        <span class="kpi-sub">awaiting review</span>
      </div>
      <div class="card kpi-card">
        <span class="kpi-label">Quiet OK Runs</span>
        <span class="kpi-value">{settled_ok}</span>
        <span class="kpi-sub">auto-settled</span>
      </div>
    </div>

    {attention_html}
    {schedules_html}
    {recent_html}
    {blueprints_html}
  </div>

  <script>
    (function () {{
      const buttons = document.querySelectorAll('.filter-btn');
      const rows = document.querySelectorAll('#loop-rows tr');
      if (!buttons.length || !rows.length) return;
      buttons.forEach(function (btn) {{
        btn.addEventListener('click', function () {{
          buttons.forEach(function (b) {{ b.classList.remove('is-active'); }});
          btn.classList.add('is-active');
          const mode = btn.getAttribute('data-filter');
          rows.forEach(function (row) {{
            const enabled = row.getAttribute('data-enabled') === 'true';
            const state = row.getAttribute('data-state');
            let show = true;
            if (mode === 'active') show = enabled;
            else if (mode === 'paused') show = !enabled;
            else if (mode === 'attention') show = state === 'attention';
            row.classList.toggle('is-hidden', !show);
          }});
        }});
      }});
    }})();
  </script>
</body>
</html>
"""


def main() -> int:
    parser = argparse.ArgumentParser(description="Render T3 Loops HTML dashboard")
    parser.add_argument("--input", "-i", help="Path to JSON snapshot (default: stdin)")
    parser.add_argument("--output", "-o", help="Output HTML file path (default: stdout)")
    args = parser.parse_args()

    if args.input:
        raw = Path(args.input).read_text(encoding="utf-8")
    else:
        raw = sys.stdin.read()

    data = json.loads(raw)
    rendered = build_html(data)

    if args.output:
        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
