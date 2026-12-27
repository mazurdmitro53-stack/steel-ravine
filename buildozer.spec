[app]
title = Steel Ravine
package.name = stalnoyovrag
# после первой публикации package.domain и package.name менять нельзя
package.domain = com.mazurdmitro53
source.dir = .
source.include_exts = py,png,pem
source.include_patterns = main.py,icon.png,presplash.png,cacert.pem
source.exclude_dirs = docs,store,bin,.github
# при каждом обновлении в магазине увеличивайте номер
version = 11.4
requirements = python3==3.10.14,hostpython3==3.10.14,pygame,openssl
android.permissions = INTERNET
orientation = landscape
fullscreen = 1
icon.filename = %(source.dir)s/icon.png
presplash.filename = %(source.dir)s/presplash.png
android.presplash_color = #1a221e
android.api = 36
android.minapi = 24
android.ndk = 28c
android.archs = arm64-v8a, armeabi-v7a
android.accept_sdk_license = True
android.release_artifact = aab
android.debug_artifact = apk
p4a.branch = v2026.05.09

[buildozer]
log_level = 2
warn_on_root = 0
