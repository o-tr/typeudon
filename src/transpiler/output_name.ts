import { compilerPathSpellingProblem } from "./compiler_path.js";

// `COM` and `LPT` followed by a digit from 1 to 9 (`COM0` is not in Microsoft's list) or by a superscript 1, 2 or 3 are devices, as are
// `CON`, `PRN`, `AUX` and `NUL`, whatever the extension.
const windowsDeviceName =
  /^(?:CON|PRN|AUX|NUL|COM[1-9\u00b9\u00b2\u00b3]|LPT[1-9\u00b9\u00b2\u00b3])$/i;

export function isSafeTASMOutputName(outputName: string): boolean {
  if (
    outputName === "" ||
    compilerPathSpellingProblem(outputName) !== undefined ||
    /[\\/<>:"|?*]/.test(outputName) ||
    !outputName.endsWith(".tasm")
  ) {
    return false;
  }
  // A portable artifact is a standalone file, never a Windows alternate
  // data stream or another reserved filename spelling.
  for (let index = 0; index < outputName.length; index++) {
    if (outputName.charCodeAt(index) < 0x20) return false;
  }
  const basename = outputName.slice(0, -".tasm".length);
  const deviceStem = basename.split(".", 1)[0];
  return deviceStem !== undefined && !windowsDeviceName.test(deviceStem);
}

/**
 * Equal for two names that may name one file. Why case- and normalization-folded: the output
 * directory may sit on a case-insensitive filesystem, which also equates `S` with `\u017f` and
 * composed with decomposed accents.
 */
export function outputNameKey(outputName: string): string {
  return outputName.normalize("NFD").toUpperCase().toLowerCase();
}
