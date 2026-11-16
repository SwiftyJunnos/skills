type Logger = { error(event: string, attrs: Record<string, unknown>): void };
const noop: Logger = { error() {} };
declare const sentry: Logger;
declare const api: { restart(): Promise<void>; messages(): Promise<string[]> };
declare function decrypt(raw: string): string;
export class Store {
  constructor(private logger: Logger = noop) {}
  async start(): Promise<boolean> {
    try { await api.restart(); return true; }
    catch { return false; }
  }
  async messages() {
    const rows = await api.messages();
    return rows.map(raw => {
      try { return decrypt(raw); }
      catch { return "unreadable"; }
    });
  }
}
export const preview = new Store();
export function finishDownload(error: Error | undefined, pending?: (error?: Error) => void) {
  pending?.(error);
}
