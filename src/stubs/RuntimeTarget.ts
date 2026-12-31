/**
 * The scripting backend name handed to a Unity-compatible backend registered with `registerUnityBackend`.
 * The stubs' own textbook answers ignore it, so it changes no default behaviour. `il2cpp` is the default
 * and `TYPEUDON_RUNTIME=mono` selects the other name. It is kept for a backend that selects by runtime;
 * the published stubs make no claim about either runtime.
 */
export type RuntimeTarget = "il2cpp" | "mono";

export const RUNTIME_TARGET_ENV = "TYPEUDON_RUNTIME";

export function runtimeTarget(): RuntimeTarget {
  const env = (
    globalThis as { process?: { env?: Record<string, string | undefined> } }
  ).process?.env;
  const value = env?.[RUNTIME_TARGET_ENV];
  if (value === undefined || value === "") {
    return "il2cpp";
  }
  if (value === "il2cpp" || value === "mono") {
    return value;
  }
  throw new Error(
    `${RUNTIME_TARGET_ENV} must be "il2cpp" or "mono", not "${value}"`,
  );
}
