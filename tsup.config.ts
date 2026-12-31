import { defineConfig } from "tsup";

const base = {
  format: ["esm"],
  target: "es2022",
  platform: "node",
  splitting: false,
  sourcemap: true,
  outDir: "dist",
  bundle: false,
} as const;

export default defineConfig([
  {
    ...base,
    entry: [
      "src/index.ts",
      "src/transpiler/**/*.ts",
      "src/stubs/!(*VRChatStubFactory).ts",
    ],
    dts: true,
    clean: true,
  },
  {
    ...base,
    entry: ["src/cli/**/*.ts"],
    dts: false,
    clean: false,
    outDir: "dist/cli",
  },
  {
    ...base,
    entry: ["src/stubs/VRChatStubFactory.js"],
    dts: false,
    clean: false,
    outDir: "dist/stubs",
  },
]);
