"""Before an APK update wipes the game folder, move the save files one level up.

Versions up to 11.1 wrote accounts inside files/app, which python-for-android
deletes on every update. This patches the unpack code so they survive.
"""
import sys

path = sys.argv[1] + "/pythonforandroid/bootstraps/common/build/src/main/java/org/kivy/android/PythonUtil.java"
code = open(path, encoding="utf-8").read()
old = """            if (cleanup_on_version_update) {
                recursiveDelete(target);
            }
            target.mkdirs();

            AssetExtract ae"""
new = """            if (cleanup_on_version_update) {
                String[] saves = {"ovrag_accounts.json", "ovrag_save.json"};
                for (String name : saves) {
                    File from = new File(target, name);
                    File to = new File(target.getParentFile(), name);
                    if (from.isFile() && !to.exists() && !from.renameTo(to)) {
                        Log.w(TAG, "Could not keep " + name);
                    }
                }
                recursiveDelete(target);
            }
            target.mkdirs();

            AssetExtract ae"""
# the same lines also occur in unpackPyBundle: patch only unpackAsset (the game folder)
head, mark, tail = code.partition("public static void unpackAsset(")
body, mark2, rest = tail.partition("public static void unpackPyBundle(")
if not mark or not mark2 or body.count(old) != 1:
    sys.exit("PythonUtil.java changed: cannot patch, refusing to build")
open(path, "w", encoding="utf-8").write(head + mark + body.replace(old, new) + mark2 + rest)
print("patched", path)
