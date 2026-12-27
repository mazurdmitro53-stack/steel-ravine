"""Real round trip to Game Jolt with the game's own code, so bad keys fail the build."""
import os
import sys

os.environ["SDL_VIDEODRIVER"] = os.environ["SDL_AUDIODRIVER"] = "dummy"
sys.path.insert(0, os.getcwd())
import main  # noqa: E402

cloud, name = main.Cloud(), "ci-check-" + os.urandom(4).hex()
assert cloud.on, "cloud_keys.py is missing"
# the log is public: describe only the shape of the key, never its characters
print("key looks like a Game Jolt private key (32 hex characters):",
      len(cloud.key) == 32 and all(c in "0123456789abcdef" for c in cloud.key.lower()),
      "| length:", len(cloud.key), "| digits only:", cloud.key.isdigit())
try:
    assert cloud.fetch(name) is None, "a missing account must read as None"
    key = cloud.keys("check-pass", "00" * 16)
    cloud.send(name, key, "00" * 16, '{"rev": 1, "pad": "%s"}' % os.urandom(8000).hex(), True)
    assert cloud.open(key, cloud.fetch(name))["rev"] == 1, "stored data does not come back"
    cloud.remove(name)
    assert cloud.fetch(name) is None, "remove did not work"
except main.CloudError as error:
    sys.exit("Game Jolt check failed: " + error.text())
print("Game Jolt online accounts: OK")
