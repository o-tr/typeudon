import { copyFile } from "node:fs/promises";

// tsup emits no declarations for the factory, so the published package ships its source as the typings.
await copyFile(
  "src/stubs/VRChatStubFactory.ts",
  "dist/stubs/VRChatStubFactory.d.ts",
);
