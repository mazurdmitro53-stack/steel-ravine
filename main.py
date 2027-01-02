# -*- coding: utf-8 -*-
"""СТАЛЬНОЙ ОВРАГ 12.5: танковая аркада для Pydroid 3 (Android).

Запуск: установить pygame (Pip -> pygame), открыть этот файл и нажать Play.
На компьютере: WASD - ехать, мышь - прицел и кнопки, пробел - огонь,
Q - тип снаряда, R, F, E - снаряжение в первом, втором и третьем слоте.
Аккаунты хранятся на устройстве в файле ovrag_accounts.json.
"""
import array
import base64
import datetime
import hashlib
import heapq
import hmac
import json
import re
import math
import os
import random
import sys
import threading
import time
import zlib

# Если картинка отображается криво или касания мимо кнопок, поставьте False.
FAST_SCREEN = True

os.environ["SDL_RENDER_SCALE_QUALITY"] = "1"  # сглаживать при растягивании на экран телефона
os.environ["SDL_TOUCH_MOUSE_EVENTS"] = "0"
os.environ["SDL_MOUSE_TOUCH_EVENTS"] = "0"
os.environ["SDL_IOS_ORIENTATIONS"] = "LandscapeLeft LandscapeRight"
import pygame

W, H = 960, 540
TILE = 60
COLS, ROWS = 88, 60
WW, WH = COLS * TILE, ROWS * TILE
CENTER = (WW / 2, WH / 2)
ZONE_R = 210
MINI = 2  # пикселей миникарты на клетку
CHUNK = 4  # клеток в куске земли: карта рисуется кусками и не занимает всю память
CHUNK_PX = CHUNK * TILE
KEY = (255, 0, 255)  # прозрачный цвет картинок танков
GUN_ARC = 0.22  # на сколько радиан ходит орудие ПТ-САУ в каждую сторону

EMPTY, ROCK, CRATE, BUSH, WATER, ICE, HOUSE, ROAD = range(8)
SOLID = (ROCK, CRATE, WATER, HOUSE)
WALLS = (ROCK, CRATE, HOUSE)
LINEUP_TIME, COUNTDOWN = 10.0, 5.0  # перед боем: составы команд, потом отсчёт

NATIONS = [("СССР", (92, 128, 78)), ("Германия", (140, 134, 112)), ("США", (110, 116, 66)),
           ("Британия", (120, 112, 70)), ("Франция", (86, 108, 140)), ("Япония", (158, 140, 90)),
           ("Китай", (80, 120, 96)), ("Европа", (104, 132, 122))]
ROMAN = ["", "I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X"]
KINDS = {"l": "лёгкий танк", "m": "средний танк", "h": "тяжёлый танк", "t": "ПТ-САУ", "a": "артиллерия"}
SHORT = {"l": "ЛТ", "m": "СТ", "h": "ТТ", "t": "ПТ", "a": "Арта"}
HP_SCALE = 1.0  # общий множитель прочности
DMG_SCALE = 1.0  # общий множитель урона и целей по урону
# опыт на изучение и цена танка по уровням
TIER_XP = [0, 0, 250, 600, 1400, 3000, 6000, 11000, 18000, 28000, 40000]
TIER_PRICE = [0, 0, 1200, 3500, 8000, 16000, 30000, 50000, 80000, 120000, 180000]
MOD_XP = [0, 40, 90, 180, 350, 650, 1100, 1800, 2700, 3800, 5000]
# ключ: (название, эффект, множитель цены, вид значка)
MODULES = {"g1": ("Орудие II", "+10% урона", 1.0, "gun"), "g2": ("Орудие III", "+12% урона, быстрее заряжается", 1.6, "gun"),
           "t1": ("Башня II", "прочность, обзор, поворот башни", 1.0, "turret"),
           "e1": ("Двигатель II", "+6% скорости", 0.5, "engine"), "e2": ("Двигатель III", "+6% скорости", 0.7, "engine"),
           "r1": ("Ходовая II", "+22% поворотливости", 0.6, "tracks")}
PREMIUM_GOLD = {5: 400, 6: 700, 7: 1100, 8: 1600, 10: 3500}
COLLECTOR_GOLD = {5: 600, 6: 900, 7: 1400, 8: 2000, 10: 5000}
WIN_GOLD = 4  # золото за каждую победу
CAT_NAME = {"": "", "premium": "премиум", "collector": "коллекционный"}
CAT_BONUS = {"": 1.0, "premium": 1.5, "collector": 2.0}  # множитель свободного опыта и серебра
# название слота, с какого уровня, два варианта
EQUIP = [("Огневая мощь", 1, [("rammer", "Досылатель", "-8% перезарядки"), ("shells", "Калибровка", "+8% урона")]),
         ("Живучесть", 3, [("hull", "Усиление", "+10% прочности"), ("screens", "Экраны", "-8% урона по вам")]),
         ("Разведка и ход", 5, [("optics", "Оптика", "+60 обзора"), ("tuning", "Форсаж", "+8% скорости")])]
CREW = [("gunner", "Наводчик", "+2% урона"), ("loader", "Заряжающий", "-2% перезарядки"),
        ("driver", "Механик-водитель", "+3% поворота"), ("commander", "Командир", "+15 обзора")]
CREW_MAX = 5
# режим «Возрождение»
LIVES = 3
RESPAWN_WAIT = 10
PERK_PRICE = {1: 100, 2: 200, 3: 400}
# Карточки: ключ -> (название, уровень, описание по строкам, свойство, величина).
# Пары I и II: свойство, название, значок, величины, числа в описании, описание
PAIRS = [
    ("power", "Мотор", "power", .15, .30, 15, 30, "+{}% к скорости|танка"),
    ("fortune", "Фортуна", "fortune", .35, .70, 35, 70, "{}% шанс нанести|максимальный урон"),
    ("armor", "Крепкая броня", "armor", .10, .20, 10, 20, "-{}% урона|по вам"),
    ("loader", "Быстрые руки", "loader", .08, .16, 8, 16, "перезарядка|быстрее на {}%"),
    ("vision", "Орлиный глаз", "vision", .12, .24, 12, 24, "+{}% к обзору"),
    ("vampire", "Вампир", "vampire", .15, .30, 15, 30, "{}% нанесённого|урона возвращает|прочность"),
    ("damage", "Калибр", "shell", .08, .16, 8, 16, "+{}% к урону"),
    ("vitality", "Живучесть", "heart", .12, .25, 12, 25, "+{}% к прочности"),
    ("regen", "Регенерация", "heart", .006, .012, "0,6", "1,2", "+{}% прочности|каждую секунду"),
    ("agility", "Юркость", "turn", .2, .4, 20, 40, "корпус крутится|на {}% быстрее"),
    ("turret", "Привод башни", "turn", .25, .5, 25, 50, "орудие наводится|на {}% быстрее"),
    ("slow", "Липкий снаряд", "snail", .25, .5, 25, 50, "попадание замедляет|врага на {}%|на 2 секунды"),
    ("camo", "Маскхалат", "leaf", .1, .2, 10, 20, "+{}% к маскировке"),
    ("shellspeed", "Порох", "shell", .2, .4, 20, 40, "снаряды летят|на {}% быстрее"),
    ("mechanic", "Механик", "gear", .5, 1.0, 50, 100, "модули чинятся|на {}% быстрее"),
    ("front", "Лобовая плита", "armor", .15, .30, 15, 30, "-{}% урона|в лоб"),
    ("flank", "Бортовые экраны", "armor", .12, .24, 12, 24, "-{}% урона|в борт и корму"),
    ("hunter", "Добивание", "target", .2, .4, 20, 40, "+{}% урона по врагу|с прочностью ниже 40%"),
    ("opener", "Первый удар", "target", .2, .4, 20, 40, "+{}% урона по врагу|с прочностью выше 90%"),
    ("close", "Ближний бой", "shell", .12, .24, 12, 24, "+{}% урона|вблизи"),
    ("sniper", "Снайпер", "target", .12, .24, 12, 24, "+{}% урона|издалека"),
    ("bulwark", "Бастион", "armor", .12, .24, 12, 24, "-{}% урона,|пока стоите"),
    ("rage", "Ярость", "last", .2, .4, 20, 40, "+{}% урона, когда|прочность ниже 35%"),
    ("greed", "Жажда", "drop", .5, 1.0, "1,5", "2", "{} капли за|секунду вместо одной"),
    ("bounty", "Охотник за головами", "drop", 40, 80, 40, 80, "+{} капель|за уничтожение"),
    ("thorns", "Шипы", "thorns", .1, .2, 10, 20, "{}% урона|возвращается врагу|(не добивает)"),
    ("spawnshield", "Щит возрождения", "armor", 1.5, 3.0, "1,5", "3", "защита после|возрождения|дольше на {} с"),
    ("crit", "Меткий выстрел", "target", .25, .5, 25, 50, "на {}% чаще ломаете|модули врага"),
]
PERKS = {}
ICON = {"titan": "heart", "berserk": "loader", "shrapnel": "inferno", "reaper": "vampire"}
for _k, _name, _icon, _v1, _v2, _s1, _s2, _text in PAIRS:
    ICON[_k] = _icon
    PERKS[_k + "1"] = (_name + " I", 1, _text.format(_s1), _k, _v1)
    PERKS[_k + "2"] = (_name + " II", 2, _text.format(_s2), _k, _v2)
PERKS.update({
    "ghost": ("Призрак", 1, "лампочка без задержки;|ушли из обзора:|вас сразу не видно", "ghost", 0),
    "last": ("Последнее безумие", 1, "смертельный урон|оставляет 1 прочность.|Раз за жизнь", "last", 0),
    "doublet": ("Дуплет", 3, "2 снаряда за выстрел,|каждый по 75% урона", "doublet", 0),
    "inferno": ("Инферно", 3, "взрывной снаряд|с двойным уроном.|Раз в 40 секунд", "inferno", 0),
    "titan": ("Титан", 3, "+40% к прочности", "titan", .4),
    "berserk": ("Берсерк", 3, "перезарядка|быстрее на 30%", "berserk", .3),
    "shrapnel": ("Шрапнель", 3, "каждый снаряд|взрывается и ранит|всех вокруг", "shrapnel", 70),
    "reaper": ("Жнец", 3, "уничтожив танк,|восстанавливаете|всю прочность", "reaper", 1),
})
PERK_COLOR = {1: (225, 228, 232), 2: (100, 150, 255), 3: (200, 110, 250)}

def perk_offer(owned):
    """по одной случайной карточке каждой цены; купленные не повторяются"""
    offer = []
    for level in (1, 2, 3):
        pool = [k for k, v in PERKS.items() if v[1] == level and k not in owned
                and not (level == 1 and k[:-1] + "2" in owned)]
        if pool:
            offer.append(random.choice(pool))
    return offer


# способности танков: работают только в «Возрождении». название -> (перезарядка, кнопка)
SKILLS = {"РЫВОК": 12, "ШКВАЛ": 20, "ДЫМ": 18, "МИНА": 10, "ЩИТ": 22, "АРТУДАР": 26, "РЕМОНТ": 30}


def skill_of(spec):
    n = spec["nation"] % 3
    return {"l": "РЫВОК", "m": ("ШКВАЛ", "ДЫМ", "МИНА")[n], "h": ("ЩИТ", "АРТУДАР", "РЕМОНТ")[n],
            "t": ("МИНА", "ДЫМ", "АРТУДАР")[n], "a": ("ДЫМ", "МИНА", "ДЫМ")[n]}[spec["kind"]]


CAMO_CHANCE = 0.55  # боты с такой же окраской, какую можно купить игроку


# снаряжение: на танк берут три предмета. ключ: (название, кнопка, цена серебром, перезарядка, описание)
# перезарядка 0: действует весь бой, цена списывается в начале боя; остальные платят за каждое применение
GEAR_SLOTS = 3
GEAR = {
    "full": ("Большой ремкомплект", "КОМБО", 600, 30, "ремонт, аптечка и огнетушитель сразу"),
    "rep": ("Ремкомплект", "РЕМ", 60, 45, "чинит один модуль"),
    "rep2": ("Набор механика", "РЕМ+", 200, 30, "чинит все модули"),
    "tracks": ("Запасные траки", "ТРАК", 30, 30, "чинит только гусеницу"),
    "motor": ("Набор водителя", "ХОД", 80, 30, "чинит двигатель и гусеницу"),
    "gunkit": ("Оружейный набор", "ОРУД", 120, 30, "чинит орудие, башню и боеукладку"),
    "heal": ("Сварочный набор", "СВАР", 500, 60, "возвращает 25% прочности"),
    "med": ("Аптечка", "АПТ", 60, 45, "лечит одного танкиста"),
    "med2": ("Большая аптечка", "АПТ+", 200, 30, "лечит весь экипаж"),
    "salts": ("Нашатырь", "НАШ", 90, 30, "лечит командира и наводчика"),
    "ext": ("Огнетушитель", "ОГН", 40, 45, "тушит пожар"),
    "foam": ("Пенный огнетушитель", "ПЕНА", 90, 45, "тушит и 15 секунд не даёт загореться"),
    "auto": ("Автоогнетушитель", "АВТО", 250, 30, "сам тушит пожар"),
    "boost": ("Форсаж", "ФОРС", 100, 45, "+35% скорости на 8 секунд"),
    "turbo": ("Турбонаддув", "ТУРБО", 220, 45, "+60% скорости на 6 секунд"),
    "adren": ("Адреналин", "АДР", 150, 45, "перезарядка быстрее на 30% на 8 секунд"),
    "ration": ("Доппаёк", "", 150, 0, "скорость, обзор и заряжание +6%"),
    "fuel": ("Хорошее топливо", "", 80, 0, "скорость +8%"),
    "binoc": ("Бинокль", "", 80, 0, "обзор +10%"),
    "powder": ("Отборный порох", "", 180, 0, "урон +5%"),
}
DEFAULT_GEAR = ["rep", "med", "ext"]
AP_PRICE = 25  # серебра за бронебойный снаряд на уровень танка
AMMO_MAX = 60
DEFAULT_LOAD = [40, 0, 20]  # обычные, бронебойные, фугасы
# модули и экипаж в бою: 0 цел, 1 повреждён (жёлтый), 2 сломан (красный)
PARTS = ("gun", "turret", "engine", "tracks", "ammo")
CREWMEN = ("commander", "gunner", "driver", "loader")
BROKEN_TEXT = {"gun": "Орудие сломано!", "turret": "Башня сломана!", "engine": "Двигатель сломан!",
               "tracks": "Гусеница сбита!", "ammo": "Взрыв боеукладки!", "commander": "Командир выбыл!",
               "gunner": "Наводчик выбыл!", "driver": "Мехвод выбыл!", "loader": "Заряжающий выбыл!"}
HURT_TEXT = {"gun": "Орудие повреждено", "turret": "Башня повреждена", "engine": "Двигатель повреждён",
             "tracks": "Гусеница повреждена", "ammo": "Боеукладка повреждена", "commander": "Командир ранен",
             "gunner": "Наводчик ранен", "driver": "Мехвод ранен", "loader": "Заряжающий ранен"}
# куда приходится попадание: чем больше число, тем вероятнее
ZONES = {"front": dict(gun=3, turret=3, driver=2, commander=1.5, gunner=1.5, loader=1, tracks=1, ammo=0.4),
         "side": dict(tracks=4.5, ammo=1.2, engine=1, loader=1.5, gunner=1, turret=1, commander=1, driver=1),
         "rear": dict(engine=4, ammo=1.5, tracks=1.5, loader=1, turret=1)}


# Уровни I и II, затем средняя и тяжёлая ветки с III по X
LINES = [
    ([("ms1", "МС-1"), ("bt7", "БТ-7")],
     [("t28", "Т-28"), ("t34", "Т-34"), ("t3485", "Т-34-85"), ("t43", "Т-43"), ("t44", "Т-44"),
      ("t54o", "Т-54 обр.1"), ("t54", "Т-54"), ("t62", "Т-62А")],
     [("t35", "Т-35"), ("kv1", "КВ-1"), ("kv1s", "КВ-1С"), ("kv85", "КВ-85"), ("is1", "ИС"),
      ("is3", "ИС-3"), ("t10", "Т-10"), ("is7", "ИС-7")]),
    ([("pz1", "Pz. I"), ("pz2", "Pz. II")],
     [("pz3", "Pz. III"), ("pz4", "Pz. IV"), ("pz4h", "Pz. IV H"), ("vk3002", "VK 30.02"), ("panther", "Panther"),
      ("panther2", "Panther II"), ("e50", "E 50"), ("leo", "Leopard 1")],
     [("nbfz", "Nb.Fz."), ("vk30", "VK 30.01 H"), ("vk36", "VK 36.01 H"), ("tiger", "Tiger I"), ("vk45", "VK 45.02"),
      ("tiger2", "Tiger II"), ("e75", "E 75"), ("maus", "Maus")]),
    ([("m1c", "M1 Combat"), ("m2a4", "M2A4")],
     [("m3lee", "M3 Lee"), ("m4", "M4 Sherman"), ("e8", "M4A3E8"), ("t20", "T20"), ("m26", "M26 Pershing"),
      ("m46", "M46 Patton"), ("m48", "M48 Patton"), ("m60", "M60")],
     [("t1h", "T1 Heavy"), ("m6", "M6"), ("m6a2", "M6A2E1"), ("t29", "T29"), ("t32", "T32"),
      ("m103", "M103"), ("t54e1", "T54E1"), ("t110", "T110E5")]),
    ([("gbs0", "Vickers Mk.I"), ("gbs1", "Vickers Mk.II")],
     [("gbm0", "Cruiser III"), ("gbm1", "Crusader"), ("gbm2", "Cromwell"), ("gbm3", "Comet"), ("gbm4", "Centurion I"), ("gbm5", "Centurion 3"), ("gbm6", "Centurion 7/1"), ("gbm7", "Chieftain")],
     [("gbh0", "Matilda"), ("gbh1", "Churchill I"), ("gbh2", "Churchill VII"), ("gbh3", "TOG II"), ("gbh4", "Black Prince"), ("gbh5", "Caernarvon"), ("gbh6", "Conqueror"), ("gbh7", "FV215b")]),
    ([("frs0", "Renault FT"), ("frs1", "D1")],
     [("frm0", "D2"), ("frm1", "SOMUA S35"), ("frm2", "SARL 42"), ("frm3", "AMX 12 t"), ("frm4", "Lorraine 40 t"), ("frm5", "AMX CDC"), ("frm6", "AMX 30 proto"), ("frm7", "AMX 30 B")],
     [("frh0", "B1"), ("frh1", "B1 bis"), ("frh2", "BDR G1B"), ("frh3", "ARL 44"), ("frh4", "AMX M4 45"), ("frh5", "AMX 50 100"), ("frh6", "AMX 50 120"), ("frh7", "AMX 50 B")]),
    ([("jps0", "Renault Otsu"), ("jps1", "Type 89")],
     [("jpm0", "Chi-He"), ("jpm1", "Chi-Nu"), ("jpm2", "Chi-To"), ("jpm3", "Chi-Ri"), ("jpm4", "STA-1"), ("jpm5", "STA-2 kai"), ("jpm6", "Type 61"), ("jpm7", "STB-1")],
     [("jph0", "Type 91"), ("jph1", "Type 95"), ("jph2", "O-I Exp."), ("jph3", "O-I"), ("jph4", "O-Ni"), ("jph5", "O-Ho"), ("jph6", "Type 4"), ("jph7", "Type 5")]),
    ([("cns0", "NC-31"), ("cns1", "Vickers Mk.E")],
     [("cnm0", "M5A1 (кит.)"), ("cnm1", "Type T-34"), ("cnm2", "T-34-1"), ("cnm3", "T-34-2"), ("cnm4", "T-34-3"), ("cnm5", "Type 59"), ("cnm6", "WZ-120"), ("cnm7", "121")],
     [("cnh0", "T-26G"), ("cnh1", "M4 (кит.)"), ("cnh2", "КВ-1 (кит.)"), ("cnh3", "WZ-131 Z"), ("cnh4", "IS-2 (кит.)"), ("cnh5", "110"), ("cnh6", "WZ-111"), ("cnh7", "113")]),
    ([("eus0", "Strv fm/21"), ("eus1", "LT vz. 35")],
     [("eum0", "LT vz. 38"), ("eum1", "Strv m/42"), ("eum2", "Strv 74"), ("eum3", "P.43"), ("eum4", "P.43 bis"), ("eum5", "P.44 Pantera"), ("eum6", "Standard B"), ("eum7", "Progetto 65")],
     [("euh0", "Strv m/40"), ("euh1", "Lago"), ("euh2", "25TP"), ("euh3", "40TP"), ("euh4", "45TP"), ("euh5", "50TP"), ("euh6", "53TP"), ("euh7", "60TP")]),
]


# ещё два танка II уровня: чтобы все ветки не росли из одной машины
SECOND_B = ["Т-26", "Pz. 35 (t)", "M2 Medium", "Medium Mk.III", "Hotchkiss H35", "Type 94", "Type 2597", "Strv m/38"]
# артиллерия с III по X, по нациям
ARTY = ["SU-26,SU-8,S-51,SU-14-1,SU-14-2,Obj. 212,Obj. 261",
        "Wespe,Pz.Sfl. IVb,Grille,Hummel,G.W. Panther,G.W. Tiger,G.W. E 100",
        "M7 Priest,M37,M41 HMC,M44,M12,M40,T92",
        "Birch Gun,Bishop,Sexton II,Crusader 5.5,FV304,FV207,Conqueror GC",
        "Lorraine 39L,AMX 105 AM,AMX 13 105 AM,AMX 13 F3,Lorr. 155 50,Lorr. 155 51,BC 155 58",
        "Ho-To,Ha-To,Ji-Ro,Type 74 SPH,Type 75 SPH,Type 99 SPH,Type 19",
        "M7G,Type 54,Type 70,Type 83,PLZ-89,PLZ-45,PLZ-05",
        "Ikv 102,Semovente 105,Semovente 149,Bandkanon,Bkan 1C,Palmaria,FH77 Archer"]
# колёсные танки с VII по X: ветки у четырёх наций
WHEELED = {4: "Hotchkiss EBR,Panhard EBR 75,Panhard EBR 90,Panhard EBR 105",
           1: "Sd.Kfz. 234,Luchs 8x8,Radpanzer 90,RKPz 90",
           0: "BA-11M,BTR-152K,BTR-60P,BTR-80A",
           2: "M8 Greyhound,T18E2 Boarhound,V-150 Commando,M1128"}
# двухствольные тяжёлые танки с VII по X: отходят от тяжёлого танка VI уровня
DOUBLES = ["ИС-2-II,ИС-6-II,ИС-4-II,СТ-II",
           "VK 45.02 Zw,Tiger II Zw,E 75 Zw,E 100 Zw",
           "M6A2 Twin,T29 Twin,T32 Twin,T110 Twin",
           "TOG Twin,Caernarvon Twin,Conqueror Twin,FV215 Twin",
           "ARL 44 Duo,AMX M4 Duo,AMX 65 Duo,AMX 50 B Duo",
           "O-I Twin,Type 91 Twin,Type 95 Twin,Type 2605 Twin",
           "WZ-110 II,WZ-111 II,WZ-114 II,WZ-5A II",
           "Strv 42 Duo,Strv 74 Duo,Emil Duo,Kranvagn Duo"]
SALVO_EXTRA = 4.0  # на столько дольше заряжаются стволы после залпа из двух
BARREL_GAP = 2.0  # пауза между выстрелами по очереди
# особые машины новых классов: (название, уровень, класс, нация, вид)
SPECIAL = [("Panhard AML Lynx", 8, "w", 4, "premium"), ("M53/M55", 8, "a", 2, "premium"),
           ("EBR 75 Mle 54", 7, "w", 4, "collector"), ("G.W. Mk. VI (e)", 6, "a", 1, "collector"),
           ("ИС-3-II", 8, "d", 0, "premium"), ("VK 90.01 Zw", 10, "d", 1, "premium"),
           ("КВ-4-II", 8, "d", 0, "collector"), ("T57 Twin", 10, "d", 2, "collector")]


# лёгкие танки и ПТ-САУ с III по X, по нациям
CODES = ("su", "de", "us", "gb", "fr", "jp", "cn", "eu")
LIGHT = ["Т-46,А-20,Т-50,МТ-25,ЛТТБ,ПТ-76,Т-54 обл.,Т-100 ЛТ",
         "Pz. 38(t),Pz. II Luchs,VK 16.02,VK 28.01,Aufkl. Panther,HWK 30,Ru 251,SPz 57",
         "M3 Stuart,M5 Stuart,M24 Chaffee,T21,T37,M41 Bulldog,T49,XM551",
         "Vickers Mk.VI,Tetrarch,Harry Hopkins,GSR 3301,LHMTV,Setter,Scorpion,Manticore",
         "AMR 35,AMX 38,ELC Even 30,AMX 12 49,AMX 13 57,AMX 13 75,AMX 13 90,AMX 13 105",
         "Ha-Go,Ke-Ni,Ke-To,Ke-Ho,M41 (яп.),Type 64 LT,Type 87 RCV,Type 16",
         "T-26 (кит.),M3 (кит.),M24 (кит.),59-16,Type 62,WZ-132,WZ-132A,WZ-132-1",
         "AH-IV,CV 33,4TP,10TP,13TP,CS-52 LIS,CS-59,CS-63"]
DESTROYERS = ["СУ-76,СУ-85Б,СУ-85,СУ-100,СУ-152,ИСУ-152,Объект 704,Объект 268",
              "Marder II,Hetzer,StuG III,Jagdpanzer IV,Jagdpanther,Ferdinand,Jagdtiger,JPz E 100",
              "T18,M8A1,M10 Wolverine,M36 Jackson,T25 AT,T28,T95,T110E4",
              "Valentine AT,Alecto,Archer,Achilles,Challenger,Charioteer,Tortoise,FV4005",
              "Somua SAu 40,S35 CA,ARL V39,AMX AC 46,AMX AC 48,AMX 50 Foch,AMX Foch,Foch 155",
              "Ho-Ni I,Ho-Ni III,Type 3 Ho-Ni,Ho-Ro,Na-To,Ho-Ri I,Type 60 SPRG,Ho-Ri III",
              "T-26G FT,M3G FT,SU-76 (кит.),60G FT,WZ-131G,T-34-2G,WZ-111-1G,WZ-113G",
              "Sav m/40,Pvlv fm/43,Ikv 72,Ikv 65,Ikv 103,UDES 03,Strv S1,Strv 103B"]


# по две премиум и две коллекционные машины на нацию: (название, уровень, класс)
PREMIUM = [("Т-34-88", 5, "m"), ("Löwe", 8, "h"), ("T34", 8, "h"), ("Caernarvon AX", 8, "h"), ("FCM 50 t", 8, "h"),
           ("STA-2", 8, "m"), ("112", 8, "h"), ("Strv 81", 7, "m"),
           ("ИС-5", 8, "h"), ("Pz. V/IV", 6, "m"), ("T26E4", 7, "m"), ("Centurion 5/1", 7, "m"), ("AMX M4 49", 7, "h"),
           ("Type 61 B", 7, "m"), ("59-Patton", 7, "m"), ("Strv 74A2", 5, "m"),
           ("Объект 260", 10, "h"), ("E 50 M", 10, "m"), ("T57 Heavy", 10, "h"), ("FV217 Badger", 10, "t"),
           ("AMX M4 54", 10, "h"), ("Type 71", 10, "h"), ("121B", 10, "m"), ("UDES 15/16", 10, "m")]
COLLECTOR = [("КВ-2", 6, "h"), ("Dicker Max", 5, "t"), ("T14", 5, "h"), ("Excelsior", 5, "h"), ("ELC bis", 6, "l"),
             ("Chi-Nu Kai", 5, "m"), ("Type 64", 6, "l"), ("Sav m/43", 6, "m"),
             ("Т-44-100", 7, "m"), ("E 25", 7, "t"), ("T23E3", 6, "m"), ("AT 15A", 6, "t"), ("AMX 13 57 GF", 5, "l"),
             ("Heavy No.VI", 6, "h"), ("Type 58", 5, "m"), ("Emil 1951", 8, "h"),
             ("Объект 907", 10, "m"), ("VK 72.01 K", 10, "h"), ("M-VI-Y", 10, "h"), ("Chieftain T95", 10, "m"),
             ("B-C 25 t", 10, "m"), ("STB-1 Kai", 10, "m"), ("WZ-132-1 GF", 10, "l"), ("Minotauro", 10, "t")]


def build_tree():
    rows = []
    for nation, (start, medium, heavy) in enumerate(LINES):
        first, second = start
        rows.append((first[0], first[1], nation, 1, "l", None, None))
        rows.append((second[0], second[1], nation, 2, "l", first[0], "g1"))
        light = [("%s_l%d" % (CODES[nation], n), x) for n, x in enumerate(LIGHT[nation].split(","))]
        destroyers = [("%s_t%d" % (CODES[nation], n), x) for n, x in enumerate(DESTROYERS[nation].split(","))]
        # два танка II уровня, у каждого свои ветки
        b = "%s_2b" % CODES[nation]
        rows.append((b, SECOND_B[nation], nation, 2, "l", first[0], "e1"))
        arty = [("%s_a%d" % (CODES[nation], n), x) for n, x in enumerate(ARTY[nation].split(","))]
        for kind, line, root, first_need in (("l", light, second[0], "t1"), ("m", medium, second[0], "g2"),
                                             ("h", heavy, b, "g2"), ("t", destroyers, b, "r1")):
            parent = root
            for n, (tid, name) in enumerate(line):
                rows.append((tid, name, nation, 3 + n, kind, parent, "g2" if n else first_need))
                parent = tid
        parent = destroyers[0][0]  # арта отходит от ветки ПТ-САУ и начинается с IV уровня
        for n, (tid, name) in enumerate(arty):
            rows.append((tid, name, nation, 4 + n, "a", parent, "g2" if n else "e1"))  # у ПТ III два продолжения
            parent = tid
        parent = heavy[3][0]  # двухствольные отходят от тяжёлого танка VI уровня
        for n, name in enumerate(DOUBLES[nation].split(",")):
            tid = "%s_d%d" % (CODES[nation], n)
            rows.append((tid, name, nation, 7 + n, "d", parent, "g2" if n else "e2"))  # у ТТ VI два продолжения
            parent = tid
        if nation in WHEELED:  # колёсные отходят от ветки лёгких танков и начинаются с VII уровня
            parent = light[3][0]
            for n, name in enumerate(WHEELED[nation].split(",")):
                tid = "%s_w%d" % (CODES[nation], n)
                rows.append((tid, name, nation, 7 + n, "w", parent, "g2" if n else "e2"))  # у ЛТ VI два продолжения
                parent = tid
    return rows


def module_parents(tier):
    """ключ модуля -> что изучить перед ним. У чётных уровней башня стоит в цепочке орудия."""
    tree = {"g1": None, "t1": None, "e1": None, "r1": None}
    if tier >= 2:
        if tier % 2 == 0 and tier > 2:
            tree["t1"], tree["g2"] = "g1", "t1"
        else:
            tree["g2"] = "g1"
    if tier >= 4:
        tree["e2"] = "e1"
    return tree


# поправки баланса: подобраны по тысячам пробных дуэлей ботов
BALANCE_KIND = {"l": 1.098, "m": 1.034, "h": 0.953, "t": 0.994, "a": 1.0}
BALANCE_NATION = [0.959, 0.978, 1.017, 1.009, 1.011, 1.013, 1.011, 1.024]


def make_spec(tid, name, nation, tier, kind, parent, need):
    k = 1 + 0.34 * (tier - 1)
    wheeled = kind == "w"  # колёсный: очень быстрый лёгкий танк
    if wheeled:
        kind = "l"
    double = kind == "d"  # двухствольный: тяжёлый танк с двумя орудиями
    if double:
        kind = "h"
    hp, dmg, speed, reload, turn, tturn, view, r, armor = {
        "l": (520, 75, 184, 1.8, 3.3, 4.4, 600, 20 + tier * 0.8, (0.9, 1.05, 1.35)),
        "m": (700, 115, 146 + tier * 3, 2.8, 2.7, 3.4, 540, 21 + tier * 0.9, (0.75, 1.0, 1.4)),
        "h": (1050, 162, 98 + tier * 2, 4.5, 1.9, 2.4, 500, 24 + tier, (0.7, 0.92, 1.4)),
        "t": (640, 185, 112 + tier * 2, 4.4, 2.1, 1.8, 530, 22 + tier * 0.8, (0.75, 1.05, 1.4)),
        "a": (430, 400, 92 + tier, 20.0, 1.5, 1.6, 480, 22 + tier * 0.8, (1.1, 1.25, 1.45)),
    }[kind]
    front, side, rear = armor
    if nation == 0:
        dmg, tturn, front = dmg * 1.08, tturn * 0.9, front * 0.93
    elif nation == 1:
        reload, dmg, view = reload * 0.92, dmg * 0.96, view + 30
    else:
        hp, tturn = hp * 1.04, tturn * 1.15
    tune = BALANCE_KIND[kind] * BALANCE_NATION[nation]
    hp, dmg = hp * tune * HP_SCALE, dmg * tune * DMG_SCALE
    spec = dict(id=tid, name=name, nation=nation, tier=tier, kind=kind, parent=parent, need=need, role=KINDS[kind],
                short=SHORT[kind], hp=400 + 60 * (tier - 4) if kind == "a" else hp * k, dmg=dmg * k, speed=speed, reload=reload, turn=turn, tturn=tturn,
                view=view, r=int(r), armor=(front, side, rear))
    if wheeled:
        spec.update(wheeled=True, role="колёсный танк", short="КТ", speed=speed * 1.42, turn=turn * 0.85,
                    hp=spec["hp"] * 0.82, armor=(1.05, 1.15, 1.4), view=view - 40)
    if double:  # каждое орудие чуть слабее обычного, зато их два
        spec.update(double=True, role="двухствольный тяжёлый танк", dmg=spec["dmg"] * 0.85, hp=spec["hp"] * 0.95)
    if kind == "a":  # дальность навесного огня и радиус взрыва
        spec.update(range=2900 + 200 * tier, blast=150 + 6 * tier)
    return spec


CLASSES = [make_spec(*row) for row in build_tree()]
for _c in CLASSES:
    _c["cat"] = ""
for _cat, _list in (("premium", PREMIUM), ("collector", COLLECTOR)):
    for _n, (_name, _tier, _kind) in enumerate(_list):
        _c = make_spec("%s%d" % (_cat[:4], _n), _name, _n % len(NATIONS), _tier, _kind, None, None)
        _c["cat"] = _cat
        # коллекционные сильнее премиум, а премиум сильнее обычных
        _power = {"premium": 1.05, "collector": 1.12}[_cat]
        _c["hp"] *= _power
        _c["dmg"] *= _power
        if _cat == "collector":
            _c["speed"] *= 1.04
        CLASSES.append(_c)
for _n, (_name, _tier, _kind, _nation, _cat) in enumerate(SPECIAL):
    _c = make_spec("spec%d" % _n, _name, _nation, _tier, _kind, None, None)
    _c["cat"] = _cat
    _power = {"premium": 1.05, "collector": 1.12}[_cat]
    _c["hp"] *= _power
    _c["dmg"] *= _power
    CLASSES.append(_c)
# крупный калибр: (урон за выстрел, перезарядка). Огромный снаряд заряжают долго.
BIG_GUNS = {"T49": (560, 9.0), "XM551": (640, 10.0)}
# танки с барабаном: (снарядов, доля урона обычного орудия)
DRUMS = {
    "T37": (4, 0.62), "M41 Bulldog": (5, 0.58),
    "AMX 13 57": (6, 0.55), "AMX 13 57 GF": (6, 0.52), "AMX 13 75": (4, 0.78),
    "AMX 13 90": (4, 0.82), "AMX 13 105": (3, 0.85), "WZ-132-1 GF": (3, 0.8),
    "Lorraine 40 t": (3, 0.8), "B-C 25 t": (3, 0.82), "P.44 Pantera": (3, 0.72),
    "Standard B": (3, 0.75), "Progetto 65": (4, 0.65),
    "AMX 50 100": (5, 0.58), "AMX 50 120": (4, 0.68), "AMX 50 B": (4, 0.72), "AMX M4 54": (4, 0.68),
    "T54E1": (4, 0.68), "T57 Heavy": (4, 0.64), "Emil 1951": (3, 0.74),
    "AMX 50 Foch": (3, 0.74), "Foch 155": (3, 0.7), "Minotauro": (4, 0.58),
    "BC 155 58": (4, 0.5),
}
# подвижность арты: быстрые самоходки заметно быстрее обычных, тяжёлые медленнее
ARTY_SPEED = {"BC 155 58": 1.6, "AMX 13 F3": 1.6, "AMX 13 105 AM": 1.6, "Lorr. 155 50": 1.45, "Lorr. 155 51": 1.45,
              "Lorraine 39L": 1.35, "M44": 1.45, "M41 HMC": 1.45, "M53/M55": 1.4, "Crusader 5.5": 1.4,
              "FH77 Archer": 1.5, "Type 19": 1.4, "G.W. Panther": 1.4, "Obj. 261": 1.35, "PLZ-05": 1.3,
              "G.W. E 100": 0.8, "T92": 0.8, "Conqueror GC": 0.85}


def shell_load(dmg, kind):
    """секунды на заряжание одного снаряда: чем мощнее, тем тяжелее и дольше"""
    return 0.08 * (dmg / DMG_SCALE) ** 0.65 * {"l": 0.92, "m": 0.96, "h": 1.08, "t": 1.0}[kind]


for _c in CLASSES:
    if _c["name"] in BIG_GUNS:
        _c["dmg"] = BIG_GUNS[_c["name"]][0]
    _n, _share = DRUMS.get(_c["name"], (1, 1.0))
    _c["dmg"] *= _share
    if _c["kind"] == "a":
        _c["reload"] = (16 + 1.2 * _c["tier"]) * (2 if _n > 1 else 1)  # огромный снаряд: долгая перезарядка
        _c["speed"] *= ARTY_SPEED.get(_c["name"], 1.0)
    else:
        _c["reload"] = _n * shell_load(_c["dmg"], _c["kind"])  # барабан заряжают по снаряду
    if _c.get("double"):  # перезарядка каждого ствола отдельно
        _c["reload"], _c["gap"] = shell_load(_c["dmg"], "h") * 1.9, BARREL_GAP
    if _n > 1:
        _c["drum"], _c["gap"] = _n, 4.0 if _c["kind"] == "a" else 0.3 + 0.0035 * _c["dmg"]
    if _c["cat"] == "collector":
        _c["reload"] *= 0.94
    if _c["name"] in BIG_GUNS:
        _c["reload"] = BIG_GUNS[_c["name"]][1]
# у каждой машины свой характер: что-то лучше, за это что-то хуже
TRAITS = (("Крепкая броня", dict(hp=1.09, speed=0.9)),
          ("Мощный двигатель", dict(speed=1.12, hp=0.92)),
          ("Тяжёлое орудие", dict(dmg=1.13, reload=1.13)),
          ("Скорострельное орудие", dict(dmg=0.89, reload=0.89)),
          ("Зоркий экипаж", dict(view=1.1, hp=0.95)),
          ("Манёвренная", dict(turn=1.18, tturn=1.18, dmg=0.95)))
for _c in CLASSES:
    _title, _mult = TRAITS[zlib.crc32(_c["name"].encode("utf-8")) % len(TRAITS)]
    _c["trait"] = _title
    _c["speed"] *= 0.97 + (zlib.crc32(_c["id"].encode("utf-8")) % 61) / 1000  # и свой ход
    for _key, _k in _mult.items():
        if _key == "hp" and _c["kind"] == "a":  # прочность арты начинается ровно с 400
            continue
        if _key in ("dmg", "reload") and _c["name"] in BIG_GUNS:  # урон крупного калибра задан отдельно
            continue
        _c[_key] *= _k
# броня в миллиметрах и пробитие орудий
CLASS_PEN = {"l": 0.85, "m": 1.0, "h": 1.08, "t": 1.22, "a": 1.3}
CLASS_ARMOR = {"l": 0.45, "m": 0.8, "h": 1.1, "t": 1.0, "a": 0.3}
BASE_FRONT = {"l": 0.9, "m": 0.75, "h": 0.7, "t": 0.75, "a": 1.1}  # прежние множители: меньше = крепче
AP_PEN, HE_PEN, HE_LEFT = 1.25, 0.55, 0.3  # бронебойный, фугас и урон фугаса без пробития


def pen_base(tier):
    return 40 + 22 * (tier - 1)


def armor_mm(spec, tier=None):
    """толщина лба, борта и кормы"""
    tier = tier or spec["tier"]
    kind = spec["kind"]
    if spec["id"] == "boss":
        front = pen_base(tier) * 1.2
    else:
        rng = zlib.crc32(("броня " + spec["id"]).encode("utf-8")) % 1000 / 1000
        front = pen_base(tier) * CLASS_ARMOR[kind] * (BASE_FRONT[kind] / spec["armor"][0]) * (0.92 + 0.16 * rng)
        if spec.get("trait") == "Крепкая броня":
            front *= 1.1
        if spec.get("wheeled"):
            front *= 0.8
    return int(front), int(front * 0.66), int(front * 0.46)


def gun_pen(spec, ammo=0, tier=None):
    pen = pen_base(tier or spec["tier"]) * CLASS_PEN[spec["kind"]]
    return int(pen * (1.0, AP_PEN, HE_PEN)[ammo])


def judge(pen, armor, angle):
    """светофор: 2 — точно пробьёт, 1 — пятьдесят на пятьдесят, 0 — не пробьёт"""
    ratio = pen * math.cos(min(abs(angle), 1.5)) / armor
    return 2 if ratio >= 1.12 else 1 if ratio >= 0.85 else 0


def facet(rel):
    """куда пришёлся снаряд: номер стороны и угол к её нормали"""
    if abs(rel) <= math.pi / 4:
        return 0, abs(rel)
    if abs(rel) >= 3 * math.pi / 4:
        return 2, math.pi - abs(rel)
    return 1, abs(abs(rel) - math.pi / 2)


# где что стоит внутри корпуса: (вперёд, вправо) в долях размера танка
PART_NAMES = {"gun": "Орудие", "turret": "Башня", "engine": "Двигатель", "tracks": "Гусеницы",
              "ammo": "Боеукладка", "commander": "Командир", "gunner": "Наводчик", "driver": "Мехвод",
              "loader": "Заряжающий"}
HIT_WIDTH, HIT_DEPTH = 0.28, 1.4  # насколько близко должен пройти снаряд и как глубоко он заходит
FIRE_CHANCE, FIRE_TIME, FIRE_DPS = 0.2, 10.0, 0.02  # пожар: шанс, секунды, доля прочности в секунду


def module_layout(spec):
    """у каждой машины своя компоновка: у каждого модуля и танкиста постоянное место"""
    rng = random.Random(zlib.crc32(("компоновка " + spec["id"]).encode("utf-8")))
    m = rng.choice((-1, 1))  # зеркальная компоновка
    front_engine = rng.random() < (0.6 if spec.get("wheeled") or spec["kind"] == "a" else 0.15)
    places = dict(turret=(0.12, 0.0), gunner=(0.2, 0.52 * m), commander=(-0.22, -0.46 * m), loader=(-0.22, 0.46 * m))
    if front_engine:
        places.update(gun=(0.86, 0.0), engine=(0.52, 0.42 * m), driver=(0.52, -0.42 * m), ammo=(-0.74, 0.0))
    else:
        rack = rng.choice(((0.54, 0.44 * m), (-0.46, 0.0)))
        places.update(gun=(0.86, 0.0), engine=(-0.82, 0.0), driver=(0.52, -0.44 * m), ammo=rack)
    places = {k: (u + rng.uniform(-0.05, 0.05), v + rng.uniform(-0.05, 0.05)) for k, (u, v) in places.items()}
    places["tracks"] = (0.0, 0.95)  # гусеницы идут по обоим бортам
    return places


def path_hits(places, start, way):
    """что лежит на пути снаряда внутри танка, по порядку; start и way — в осях корпуса"""
    found = []
    (u0, v0), (du, dv) = start, way
    for key, (u, v) in places.items():
        if key == "tracks":
            for side in (-0.95, 0.95):
                if abs(dv) > 0.05:
                    d = (side - v0) / dv
                    if 0 <= d <= HIT_DEPTH and abs(u0 + du * d) <= 1.0:
                        found.append((d, key))
                elif abs(v0 - side) < 0.2:
                    found.append((0.0, key))
            continue
        d = (u - u0) * du + (v - v0) * dv
        if -0.2 <= d <= HIT_DEPTH and abs((u - u0) * dv - (v - v0) * du) <= HIT_WIDTH:
            found.append((d, key))
    return [key for _, key in sorted(found)]


LIGHTS = ((235, 70, 55), (240, 200, 60), (90, 220, 100))
# прозвища ботов, чтобы бой выглядел живее
def make_nicks(total=5000):
    """несколько тысяч разных прозвищ из имён, слов и приписок; список всегда один и тот же"""
    names = ("Витя Саня Лёха Дима Макс Артём Коля Вова Серёга Паша Игорь Женя Андрей Никита Кирилл Ваня Олег Юра Миша "
             "Толик Гриша Стас Влад Рома Денис Богдан Тарас Ярик Назар Остап Маша Настя Катя Даша Оля Misha Sanya "
             "Dimon Zheka Vova Kirill Andriy Taras Maks Artem Denis Vlad Roman Bogdan Alex John Mike Nick Tom Hans "
             "Fritz Pierre Marco Carlos Pedro Janek Tomek Kuba Piotr Anna Kate Lisa Emma").split()
    words = ("Волк Медведь Барсук Ёж Гусь Кот Лис Тигр Орёл Сокол Ворон Бобёр Кабан Лось Шмель Пельмень Калач Борщ "
             "Бульдозер Танкист Снайпер Рыбак Дед Батя Шеф Капитан Wolf Bear Fox Tiger Eagle Hawk Raven Shark Cobra "
             "Viper Panther Dragon Ghost Shadow Storm Frost Blaze Hunter Sniper Ranger Rider Joker Ninja Samurai "
             "Viking Pirate King Boss Tank Panzer Turbo Rocket Thunder Iron Steel Lucky Crazy Silent Dark").split()
    firsts = ("Злой Тихий Шустрый Дикий Ночной Старый Хитрый Бравый Грозный Сонный Big Mad Old Red Black Iron Dark "
              "Crazy Super Mega Silent Lucky").split()
    tails = ("Tank UA pro YT TV GG XD Play Game Top Best One Boy Man").split()
    rng = random.Random(2026)
    number = lambda: str(rng.randrange(1980, 2016) if rng.random() < 0.3 else rng.randrange(1, 1000))
    made = dict.fromkeys(("Дед Мазай", "Кот_в_танке", "DeadEye", "Max_Power", "NoobMaster", "BlitzKing", "Дядя Коля"))
    while len(made) < total:
        name, word = rng.choice(names), rng.choice(words)
        nick = rng.choice((
            lambda: name + number(), lambda: name + "_" + number(), lambda: name + "_" + rng.choice(tails),
            lambda: word + number(), lambda: word + "_" + rng.choice(tails),
            lambda: rng.choice(firsts) + " " + word, lambda: rng.choice(firsts) + word + number(),
            lambda: "xX" + word + "Xx", lambda: name + " " + word, lambda: word + "_" + name,
            lambda: name, lambda: word))()
        if len(nick) <= 16:
            made[nick] = None
    return list(made)


NICKS = make_nicks()
# порог отхода, когда прятаться на перезарядке, и дистанция боя
TEMPERS = {"rush": (0.18, 3.5, 0.75), "calm": (0.3, 1.8, 1.0), "careful": (0.45, 1.0, 1.15)}
BY_ID = {c["id"]: i for i, c in enumerate(CLASSES)}
BOSS = dict(cat="", id="boss", name="Колосс", nation=0, tier=4, kind="h", role="босс", short="", hp=6500 * HP_SCALE, speed=74, turn=1.2,
            tturn=1.7, dmg=270 * DMG_SCALE, reload=4.2, view=900, r=46, armor=(0.6, 0.85, 1.3), burst=2, splash=60,)
ALL = CLASSES + [BOSS]


# старший модуль включает прибавку младшего и заменяет его на танке
LOWER = {"g2": "g1", "e2": "e1"}


def top_mods(mods):
    """по одному модулю каждого типа: остаётся старший"""
    hidden = {LOWER[m] for m in mods if m in LOWER}
    return [m for m in mods if m not in hidden]


def stats_of(spec, mods=(), equip=(), crew=None):
    """характеристики с учётом модулей, оборудования и экипажа"""
    crew = crew or {}
    mods = set(mods) | {LOWER[m] for m in mods if m in LOWER}
    on = lambda key, k: k if key in mods or key in equip else 1.0
    lvl = lambda key: crew.get(key, 0)
    camo, moving = {"l": (0.34, 0.34), "m": (0.22, 0.14), "h": (0.10, 0.05), "t": (0.32, 0.16),
                    "a": (0.20, 0.10)}[spec["kind"]]
    return dict(
        hp=spec["hp"] * on("t1", 1.08) * on("hull", 1.10),
        dmg=spec["dmg"] * on("g1", 1.10) * on("g2", 1.12) * on("shells", 1.08) * (1 + 0.02 * lvl("gunner")),
        reload=spec["reload"] * on("g2", 0.94) * on("rammer", 0.92) * (1 - 0.02 * lvl("loader")),
        speed=spec["speed"] * on("e1", 1.06) * on("e2", 1.06) * on("tuning", 1.08),
        turn=spec["turn"] * on("r1", 1.22) * (1 + 0.03 * lvl("driver")),
        tturn=spec["tturn"] * on("t1", 1.2),
        view=spec["view"] + (40 if "t1" in mods else 0) + (60 if "optics" in equip else 0) + 15 * lvl("commander"),
        taken=on("screens", 0.92), camo=camo, camo_move=moving)


def module_price(spec, mod):
    xp = int(MOD_XP[spec["tier"]] * MODULES[mod][2])
    return xp, xp * 4


def mod_name(key, spec):
    return "Рубка II" if key == "t1" and spec["kind"] in ("t", "a") else MODULES[key][0]


def all_modules(spec):
    return list(module_parents(spec["tier"]))


# ряды дерева: лёгкие, средние, тяжёлые, ПТ, арта, колёсные и особые машины
def tree_rows(nation):
    """высота веток: колёсные стоят прямо под лёгкими, арта — прямо под ПТ-САУ"""
    order = ["l", "w", "m", "h", "d", "t", "a"] if nation in WHEELED else ["l", "m", "h", "d", "t", "a"]
    rows = {key: 150 + 70 * n for n, key in enumerate(order)}
    rows["x"] = rows["a"] + 80
    rows["2a"] = (rows["l"] + rows["m"]) // 2
    rows["2b"] = (rows["h"] + rows["t"]) // 2
    rows["1"] = (rows["2a"] + rows["2b"]) // 2
    return rows


def tree_row(c):
    if c["cat"]:
        return "x"
    if c["tier"] < 3:
        return "1" if c["tier"] == 1 else "2b" if c["id"].endswith("_2b") else "2a"
    return "w" if c.get("wheeled") else "d" if c.get("double") else c["kind"]


def children(tid):
    return [c for c in CLASSES if c["parent"] == tid]


def is_elite(save, tid):
    mods = save["owned_mods"].get(tid, [])
    return all(m in mods for m in all_modules(CLASSES[BY_ID[tid]])) \
        and all(c["id"] in save["researched"] for c in children(tid))


def mark_damage(tier, mode):
    """урон (свой + по засвету), равный 100% для отметки; None: режим не считается"""
    factor = {"capture": 1.0, "team": 1.8, "ffa": 1.4, "revive": 2.0}.get(mode)
    return factor and 700 * DMG_SCALE * (1 + 0.34 * (tier - 1)) * 4.5 * factor


MARK_LEVELS = (65, 75, 95)
NORMAL_MODES = ("capture", "team", "ffa")
# ежедневные задания: счётчик, сколько нужно, описание. За каждое 12 очков
QUEST_POINTS = 12
QUESTS = [("battles", 1, "Сыграйте 1 бой"), ("battles", 3, "Сыграйте 3 боя"), ("wins", 1, "Победите 1 раз"),
          ("wins", 2, "Победите 2 раза"), ("damage", 1000, "Нанесите 1000 урона"),
          ("kills", 1, "Уничтожьте 1 танк"), ("spotted", 2, "Засветите 2 танка"), ("hits", 5, "Попадите 5 раз"),
          ("pens", 10, "Пробейте броню 10 раз"), ("xp", 600, "Заработайте 600 опыта")]
DAY_CHESTS = (30, 70, 100, 120)
WEEK_CHESTS = (320, 600)
# задания батл пасса: каждый день три из списка, каждое даёт один уровень
PASS_QUESTS = [("damage", 4000, "Нанесите 4000 урона"), ("wins", 3, "Победите 3 раза"),
               ("kills", 4, "Уничтожьте 4 танка"), ("pens", 15, "Пробейте 15 раз"), ("battles", 5, "Сыграйте 5 боёв"),
               ("spotted", 4, "Засветите 4 танка"), ("hits", 20, "Попадите 20 раз"),
               ("blocked", 500, "Отбейте бронёй 500"), ("xp", 2000, "Заработайте 2000 опыта")]
PASS_LEVELS = 60


def pass_today(day=None):
    day = day or datetime.date.today()
    return [PASS_QUESTS[(day.toordinal() * 3 + i) % len(PASS_QUESTS)] for i in range(3)]


def refresh_quests(save, day=None):
    """сбрасывает задания: каждый день, по понедельникам в 00:00 и батл пасс первого числа"""
    day = day or datetime.date.today()
    q = save.setdefault("q", {})
    today, week, month = str(day), "%d-%02d" % tuple(day.isocalendar())[:2], "%d-%02d" % (day.year, day.month)
    if q.get("day") != today:
        q.update(day=today, c={}, day_taken=[])
    if q.get("week") != week:
        q.update(week=week, points=0, week_taken=[])
    if q.get("month") != month:
        q.update(month=month, level=0, pass_taken=[])
    return q


def quests_done(q, quests):
    return [n for n, (key, goal, _) in enumerate(quests) if q["c"].get(key, 0) >= goal]


def add_progress(save, gained, day=None):
    """итоги боя идут в задания; возвращает (новых заданий, новых уровней пасса)"""
    q = refresh_quests(save, day)
    daily, season = len(quests_done(q, QUESTS)), len(quests_done(q, pass_today(day)))
    for key, value in gained.items():
        q["c"][key] = q["c"].get(key, 0) + int(value)
    daily = len(quests_done(q, QUESTS)) - daily
    level = q["level"]
    q["points"] += daily * QUEST_POINTS
    q["level"] = min(PASS_LEVELS, level + len(quests_done(q, pass_today(day))) - season)
    return daily, q["level"] - level


def pass_reward(level, month):
    """награда уровня: (вид, количество или номер танка, подпись)"""
    if level in (30, 60):
        cat = "premium" if level == 30 else "collector"
        pool = [c for c in CLASSES if c["cat"] == cat and c["tier"] < 10]
        y, m = (int(x) for x in month.split("-"))
        c = pool[(y * 12 + m) % len(pool)]
        return "tank", c["id"], c["name"]
    if level % 5 == 0:
        return "chest", 1 if level % 10 == 0 else 0, "Большой сундук" if level % 10 == 0 else "Сундук"
    kind = level % 5
    if kind == 2:
        return "free_xp", 150 + level * 5, "%d своб. опыта" % (150 + level * 5)
    if kind == 3:
        return "gold", 20 + level, "%d золота" % (20 + level)
    return "silver", 3000 + level * 200, "%d серебра" % (3000 + level * 200)


def give_tank(save, tid):
    c = CLASSES[BY_ID[tid]]
    if tid in save["garage"]:
        gold = COLLECTOR_GOLD[c["tier"]] // 2
        save["gold"] += gold
        return "%s уже есть: +%d золота" % (c["name"], gold)
    save["garage"].append(tid)
    save["researched"].append(tid)
    return "ТАНК: %s (%s)!" % (c["name"], CAT_NAME[c["cat"]])


def claim_pass(save, level):
    q = refresh_quests(save)
    if level > q["level"] or level in q["pass_taken"]:
        return []
    q["pass_taken"].append(level)
    kind, value, label = pass_reward(level, q["month"])
    if kind == "tank":
        return [give_tank(save, value)]
    if kind == "chest":
        return open_chest(save, value)
    save[kind] += value
    return ["+" + label]


# название, цвет круга, цвет рисунка, рисунок
AVATARS = [
    ("Новобранец", (70, 92, 60), (220, 225, 200), "tank"), ("Звезда", (130, 50, 46), (250, 215, 90), "star"),
    ("Щит", (52, 72, 108), (200, 214, 235), "shield"), ("Волк", (40, 52, 70), (170, 180, 195), "wolf"),
    ("Лис", (60, 78, 60), (235, 130, 50), "fox"), ("Медведь", (48, 70, 82), (150, 104, 70), "bear"),
    ("Кот", (100, 70, 120), (240, 200, 130), "cat"), ("Сова", (36, 40, 66), (190, 150, 110), "owl"),
    ("Череп", (60, 30, 36), (232, 228, 214), "skull"), ("Пламя", (60, 34, 24), (250, 140, 40), "flame"),
    ("Молния", (50, 44, 90), (255, 230, 90), "bolt"), ("Снежинка", (44, 96, 130), (235, 248, 255), "snow"),
    ("Корона", (96, 34, 60), (250, 205, 70), "crown"), ("Мишень", (60, 60, 60), (240, 90, 70), "target"),
    ("Ракета", (22, 28, 56), (225, 232, 240), "rocket"), ("Призрак", (30, 66, 74), (130, 235, 235), "ghost"),
    ("Дракон", (84, 24, 30), (90, 200, 110), "dragon"), ("Орёл", (34, 74, 120), (130, 90, 56), "eagle"),
    ("Панда", (70, 130, 90), (244, 244, 238), "panda"), ("Тигр", (40, 60, 50), (240, 150, 40), "tiger"),
    ("Акула", (20, 90, 130), (150, 170, 190), "shark"), ("Робот", (56, 40, 84), (176, 190, 206), "robot"),
    ("Каска", (150, 128, 84), (96, 116, 70), "helmet"), ("Якорь", (26, 50, 92), (222, 230, 240), "anchor"),
    ("Клинки", (90, 40, 40), (220, 226, 234), "swords"), ("Медаль", (36, 52, 66), (246, 196, 60), "medal"),
    ("Клевер", (28, 70, 40), (100, 220, 100), "clover"), ("Солнце", (60, 130, 190), (255, 214, 60), "sun"),
    ("Луна", (16, 20, 48), (236, 232, 200), "moon"), ("Ниндзя", (110, 30, 36), (38, 40, 52), "ninja"),
    ("Пришелец", (44, 26, 70), (140, 230, 120), "alien"), ("Планета", (12, 14, 34), (230, 150, 90), "planet")]
# название, верх неба, низ неба, горы, земля, частицы
BACKDROPS = [
    ("Зима", (60, 90, 130), (180, 200, 220), (110, 130, 160), (215, 224, 232), "snow"),
    ("Закат", (70, 40, 90), (240, 140, 80), (90, 50, 80), (70, 46, 50), ""),
    ("Ночь", (8, 12, 34), (40, 56, 96), (20, 28, 52), (26, 32, 40), "stars"),
    ("Пустыня", (90, 150, 200), (240, 214, 160), (176, 128, 90), (206, 170, 108), ""),
    ("Лес", (90, 140, 160), (190, 214, 190), (52, 94, 66), (78, 108, 60), ""),
    ("Пожар", (40, 14, 14), (200, 80, 30), (50, 24, 22), (40, 30, 28), "sparks"),
    ("Сияние", (6, 16, 36), (30, 80, 90), (18, 40, 56), (190, 208, 220), "aurora"),
    ("Весна", (120, 180, 235), (225, 240, 250), (110, 160, 110), (120, 170, 80), "petals"),
    ("Космос", (4, 4, 14), (30, 14, 56), (50, 40, 70), (86, 80, 100), "stars"),
    ("Золото", (60, 44, 10), (214, 170, 60), (110, 82, 30), (90, 70, 34), "sparks"),
    ("Дождь", (44, 54, 70), (120, 136, 150), (62, 76, 84), (68, 78, 62), "rain"),
    ("Светлячки", (10, 24, 40), (40, 90, 90), (16, 46, 40), (24, 40, 26), "fireflies"),
    ("Осень", (110, 150, 190), (246, 214, 160), (170, 94, 40), (140, 96, 44), "leaves"),
    ("Гроза", (18, 18, 34), (76, 70, 110), (34, 34, 54), (44, 46, 44), "storm"),
    ("Город", (40, 30, 70), (240, 150, 110), (44, 40, 66), (56, 54, 62), "city"),
    ("Море", (60, 140, 210), (200, 232, 244), (40, 116, 160), (214, 190, 134), "sea"),
    ("Вулкан", (30, 10, 16), (160, 54, 30), (46, 26, 28), (36, 28, 28), "volcano"),
    ("Сакура", (150, 160, 220), (255, 214, 224), (180, 120, 160), (130, 160, 96), "sakura"),
    ("Рассвет", (50, 60, 120), (255, 180, 130), (90, 80, 130), (74, 76, 66), "sunrise"),
    ("Марс", (90, 40, 30), (230, 140, 90), (140, 66, 40), (170, 90, 54), "mars")]
FREE_AVATARS, FREE_BGS = (0, 1, 2), (0, 1)


def has_look(save, kind, n):
    return n in (FREE_AVATARS if kind == "avatars" else FREE_BGS) or n in save[kind]


def draw_avatar(size, index):
    """круглая аватарка, нарисованная фигурами"""
    _, back, c, art = AVATARS[index]
    img = pygame.Surface((200, 200), pygame.SRCALPHA)
    d = pygame.draw
    dark = (24, 24, 28)

    def poly(color, *pts):
        d.polygon(img, color, pts)

    def eyes(y, dx, r=8, color=dark):
        for s in (-1, 1):
            d.circle(img, color, (100 + s * dx, y), r)
    d.circle(img, back, (100, 100), 98)
    d.circle(img, shade(back, 1.25), (100, 100), 80)
    if art == "tank":
        d.rect(img, shade(c, .5), (44, 112, 112, 36), border_radius=18)
        for x in (62, 87, 113, 138):
            d.circle(img, c, (x, 130), 10)
        d.rect(img, c, (52, 92, 96, 24), border_radius=6)
        d.rect(img, c, (70, 64, 54, 32), border_radius=12)
        d.rect(img, c, (118, 72, 56, 10))
    elif art == "star":
        pts = [(100 + math.sin(i * math.pi / 5) * (66 if i % 2 == 0 else 28),
                104 - math.cos(i * math.pi / 5) * (66 if i % 2 == 0 else 28)) for i in range(10)]
        poly(c, *pts)
    elif art == "shield":
        poly(c, (52, 48), (148, 48), (142, 118), (100, 162), (58, 118))
        poly(shade(c, .6), (100, 62), (132, 62), (128, 112), (100, 142))
    elif art in ("wolf", "fox", "cat"):
        ear = {"wolf": 30, "fox": 26, "cat": 40}[art]
        for s in (-1, 1):
            poly(c, (100 + s * 58, ear), (100 + s * 62, 100), (100 + s * 14, 66))
            poly(shade(c, .6), (100 + s * 50, ear + 20), (100 + s * 50, 84), (100 + s * 28, 68))
        if art == "cat":
            d.circle(img, c, (100, 108), 52)
            for s in (-1, 1):
                for y in (118, 130):
                    d.line(img, dark, (100 + s * 20, 124), (100 + s * 72, y - 8), 3)
        else:
            poly(c, (40, 84), (100, 58), (160, 84), (138, 128), (100, 168), (62, 128))
            if art == "fox":
                for s in (-1, 1):
                    poly((245, 240, 228), (100 + s * 56, 100), (100 + s * 12, 122), (100, 166))
        eyes(98, 24, 8, (250, 210, 60) if art == "wolf" else dark)
        d.circle(img, dark, (100, 150 if art != "cat" else 122), 9)
    elif art == "bear":
        for s in (-1, 1):
            d.circle(img, c, (100 + s * 46, 58), 24)
            d.circle(img, shade(c, 1.3), (100 + s * 46, 58), 11)
        d.circle(img, c, (100, 108), 58)
        d.ellipse(img, shade(c, 1.4), (70, 108, 60, 46))
        eyes(90, 24)
        d.ellipse(img, dark, (86, 112, 28, 18))
    elif art == "owl":
        poly(c, (48, 36), (80, 62), (120, 62), (152, 36), (152, 120), (100, 170), (48, 120))
        for s in (-1, 1):
            d.circle(img, (245, 240, 225), (100 + s * 28, 92), 27)
            d.circle(img, (250, 180, 40), (100 + s * 28, 92), 15)
            d.circle(img, dark, (100 + s * 28, 92), 8)
        poly((240, 150, 40), (88, 112), (112, 112), (100, 134))
    elif art == "skull":
        d.circle(img, c, (100, 88), 52)
        d.rect(img, c, (70, 112, 60, 44), border_radius=10)
        eyes(96, 22, 16)
        poly(dark, (100, 108), (90, 126), (110, 126))
        for x in (84, 100, 116):
            d.line(img, dark, (x, 138), (x, 154), 5)
    elif art == "flame":
        poly(c, (100, 30), (128, 76), (146, 68), (150, 126), (126, 164), (74, 164), (50, 126), (62, 82), (80, 98))
        poly((255, 220, 90), (102, 84), (126, 128), (114, 158), (86, 158), (74, 130), (90, 120))
    elif art == "bolt":
        poly(c, (116, 26), (58, 112), (94, 112), (78, 176), (146, 82), (106, 82), (134, 26))
    elif art == "snow":
        for i in range(6):
            a = i * math.pi / 3
            x, y = 100 + math.cos(a) * 66, 100 + math.sin(a) * 66
            d.line(img, c, (100, 100), (x, y), 9)
            for b in (a - 0.8, a + 0.8):
                mx, my = 100 + math.cos(a) * 40, 100 + math.sin(a) * 40
                d.line(img, c, (mx, my), (mx + math.cos(b) * 22, my + math.sin(b) * 22), 7)
    elif art == "crown":
        poly(c, (46, 140), (38, 62), (74, 96), (100, 46), (126, 96), (162, 62), (154, 140))
        d.rect(img, c, (46, 146, 108, 16))
        for x, y in ((38, 60), (100, 44), (162, 60)):
            d.circle(img, c, (x, y), 9)
        eyes(122, 26, 9, (200, 50, 70))
    elif art == "target":
        for r, col in ((66, c), (50, (245, 245, 245)), (34, c), (18, (245, 245, 245)), (7, c)):
            d.circle(img, col, (100, 100), r)
    elif art == "rocket":
        poly(c, (100, 24), (128, 66), (128, 130), (72, 130), (72, 66))
        d.circle(img, (80, 150, 230), (100, 80), 15)
        for s in (-1, 1):
            poly((220, 80, 60), (100 + s * 28, 98), (100 + s * 56, 148), (100 + s * 28, 134))
        poly((255, 170, 40), (80, 134), (120, 134), (100, 178))
    elif art == "dragon":
        poly(c, (46, 30), (86, 62), (114, 62), (154, 30), (148, 92), (132, 150), (100, 174), (68, 150), (52, 92))
        for s in (-1, 1):
            poly((250, 220, 110), (100 + s * 46, 36), (100 + s * 30, 70), (100 + s * 58, 62))
            poly((255, 210, 60), (100 + s * 40, 88), (100 + s * 12, 100), (100 + s * 34, 106))
            d.circle(img, dark, (100 + s * 14, 148), 6)
        poly(shade(c, .65), (100, 62), (112, 96), (100, 132), (88, 96))
    elif art == "eagle":
        d.circle(img, (244, 242, 232), (100, 92), 54)
        poly(c, (40, 190), (58, 122), (100, 150), (142, 122), (160, 190))
        poly((250, 186, 40), (88, 96), (134, 104), (146, 132), (124, 122), (100, 138))
        eyes(78, 24, 9)
        d.line(img, dark, (60, 60), (92, 70), 7)
        d.line(img, dark, (140, 60), (108, 70), 7)
    elif art == "panda":
        for s in (-1, 1):
            d.circle(img, dark, (100 + s * 48, 56), 24)
        d.circle(img, c, (100, 108), 60)
        for s in (-1, 1):
            d.ellipse(img, dark, (100 + s * 26 - 17, 82, 34, 42))
            d.circle(img, c, (100 + s * 24, 100), 8)
            d.circle(img, dark, (100 + s * 23, 101), 4)
        d.ellipse(img, dark, (88, 126, 24, 16))
    elif art == "tiger":
        for s in (-1, 1):
            d.circle(img, c, (100 + s * 46, 58), 22)
            d.circle(img, (250, 225, 200), (100 + s * 46, 60), 10)
        d.circle(img, c, (100, 108), 60)
        d.ellipse(img, (250, 244, 232), (64, 110, 72, 50))
        for s in (-1, 1):
            for y in (80, 104, 126):
                poly(dark, (100 + s * 60, y - 6), (100 + s * 60, y + 8), (100 + s * 30, y + 4))
        poly(dark, (92, 50), (100, 80), (108, 50))
        eyes(94, 24, 9, (60, 140, 60))
        poly(dark, (90, 118), (110, 118), (100, 130))
    elif art == "shark":
        poly(c, (100, 22), (134, 82), (166, 112), (138, 116), (132, 170), (68, 170), (62, 116), (34, 112), (66, 82))
        poly((236, 240, 244), (72, 122), (128, 122), (118, 170), (82, 170))
        poly((150, 30, 40), (78, 128), (122, 128), (100, 154))
        for x in (84, 96, 108):
            poly((255, 255, 255), (x, 128), (x + 8, 128), (x + 4, 138))
        eyes(92, 24, 7)
    elif art == "robot":
        d.line(img, c, (100, 34), (100, 60), 7)
        d.circle(img, (250, 90, 70), (100, 32), 11)
        d.rect(img, c, (50, 58, 100, 100), border_radius=18)
        for s in (-1, 1):
            d.rect(img, shade(c, .7), (100 + s * 54 - 8, 88, 16, 36), border_radius=6)
        d.rect(img, dark, (60, 76, 80, 36), border_radius=10)
        eyes(94, 20, 10, (90, 240, 250))
        for x in range(70, 132, 12):
            d.line(img, dark, (x, 128), (x, 144), 5)
    elif art == "helmet":
        d.ellipse(img, c, (42, 46, 116, 130))
        d.rect(img, back, (30, 122, 140, 70))
        d.rect(img, shade(c, .7), (32, 110, 136, 20), border_radius=10)
        d.ellipse(img, shade(c, 1.3), (70, 56, 34, 20))
        pts = [(100 + math.sin(i * math.pi / 5) * (20 if i % 2 == 0 else 8),
                88 - math.cos(i * math.pi / 5) * (20 if i % 2 == 0 else 8)) for i in range(10)]
        poly((220, 60, 50), *pts)
        d.arc(img, shade(c, .5), (58, 100, 84, 66), math.pi, math.tau, 7)
    elif art == "anchor":
        d.circle(img, c, (100, 48), 18, 9)
        d.line(img, c, (100, 64), (100, 164), 13)
        d.line(img, c, (68, 84), (132, 84), 11)
        d.arc(img, c, (44, 68, 112, 98), math.pi, math.tau, 13)
        for s in (-1, 1):
            poly(c, (100 + s * 68, 100), (100 + s * 40, 120), (100 + s * 64, 130))
    elif art == "swords":
        for s in (-1, 1):
            d.line(img, c, (100 - s * 54, 46), (100 + s * 36, 136), 13)
            poly(c, (100 - s * 66, 34), (100 - s * 44, 48), (100 - s * 56, 60))
            d.line(img, (240, 196, 70), (100 + s * 16, 144), (100 + s * 48, 112), 11)
            d.line(img, (150, 100, 50), (100 + s * 34, 134), (100 + s * 58, 158), 13)
    elif art == "medal":
        poly((210, 60, 50), (62, 24), (90, 24), (112, 90), (86, 98))
        poly((60, 110, 190), (138, 24), (110, 24), (88, 90), (114, 98))
        d.circle(img, shade(c, .7), (100, 124), 50)
        d.circle(img, c, (100, 124), 42)
        pts = [(100 + math.sin(i * math.pi / 5) * (30 if i % 2 == 0 else 13),
                126 - math.cos(i * math.pi / 5) * (30 if i % 2 == 0 else 13)) for i in range(10)]
        poly(shade(c, 1.3), *pts)
    elif art == "clover":
        d.line(img, shade(c, .6), (102, 100), (130, 172), 11)
        for dx, dy in ((0, -34), (34, 0), (0, 34), (-34, 0)):
            d.circle(img, c, (100 + dx, 96 + dy), 30)
            d.line(img, shade(c, .65), (100, 96), (100 + dx, 96 + dy), 5)
    elif art == "sun":
        for i in range(12):
            a = i * math.pi / 6
            poly(c, (100 + math.cos(a) * 76, 100 + math.sin(a) * 76),
                 (100 + math.cos(a - .2) * 50, 100 + math.sin(a - .2) * 50),
                 (100 + math.cos(a + .2) * 50, 100 + math.sin(a + .2) * 50))
        d.circle(img, c, (100, 100), 42)
        eyes(92, 16, 6)
        d.arc(img, dark, (78, 88, 44, 34), math.pi, math.tau, 5)
    elif art == "moon":
        d.circle(img, c, (96, 100), 58)
        d.circle(img, shade(back, 1.25), (126, 82), 48)
        for x, y, r in ((150, 62, 5), (160, 118, 4), (132, 40, 3), (146, 150, 3)):
            d.circle(img, c, (x, y), r)
    elif art == "ninja":
        d.circle(img, c, (100, 102), 60)
        d.rect(img, (240, 200, 160), (50, 76, 100, 36), border_radius=16)
        eyes(94, 22, 8)
        d.line(img, dark, (66, 78), (92, 86), 6)
        d.line(img, dark, (134, 78), (108, 86), 6)
        poly((200, 50, 50), (150, 60), (184, 44), (170, 76), (186, 96), (154, 78))
    elif art == "alien":
        poly(c, (100, 30), (150, 50), (160, 92), (124, 148), (100, 170), (76, 148), (40, 92), (50, 50))
        for s in (-1, 1):
            poly(dark, (100 + s * 14, 104), (100 + s * 46, 74), (100 + s * 46, 104), (100 + s * 26, 118))
            d.circle(img, (255, 255, 255), (100 + s * 36, 90), 5)
        d.line(img, dark, (90, 144), (110, 144), 4)
    elif art == "planet":
        d.circle(img, c, (100, 100), 48)
        d.arc(img, shade(c, .7), (56, 66, 88, 60), math.pi, math.tau, 8)
        d.circle(img, shade(c, 1.25), (84, 80), 12)
        d.arc(img, (230, 220, 180), (24, 78, 152, 52), math.pi * .85, math.pi * 2.15, 8)
        for x, y in ((48, 50), (156, 56), (60, 158), (150, 150)):
            d.circle(img, (240, 244, 255), (x, y), 4)
    else:  # призрак
        d.circle(img, c, (100, 86), 50)
        poly(c, (50, 86), (150, 86), (150, 166), (125, 146), (100, 166), (75, 146), (50, 166))
        eyes(86, 20, 11)
    gloss = pygame.Surface((200, 200), pygame.SRCALPHA)
    d.ellipse(gloss, (255, 255, 255, 34), (30, 12, 140, 76))  # блик сверху
    img.blit(gloss, (0, 0))
    d.circle(img, (120, 98, 46), (100, 100), 98, 9)
    d.circle(img, (236, 218, 150), (100, 100), 96, 5)
    return pygame.transform.smoothscale(img, (size, size))


def draw_backdrop(index):
    """фон профиля: небо, горы, танк и погода"""
    _, top, low, hills, ground, extra = BACKDROPS[index]
    img = pygame.Surface((W, H)).convert()
    d = pygame.draw
    rng = random.Random(100 + index)
    mix = lambda a, b, k: tuple(int(x + (y - x) * k) for x, y in zip(a, b))
    for y in range(400):
        img.fill(mix(top, low, y / 400), (0, y, W, 1))
    if extra == "stars":
        for _ in range(130):
            img.fill((230, 235, 255), (rng.randrange(W), rng.randrange(300), 2, 2))
        d.circle(img, (225, 228, 240), (790, 110), 34)
    elif extra == "aurora":
        veil = pygame.Surface((W, 300), pygame.SRCALPHA)
        for n, col in enumerate(((80, 255, 160, 60), (90, 200, 255, 50), (180, 120, 255, 40))):
            pts = [(x, 90 + n * 34 + math.sin(x / 110 + n * 2) * 36) for x in range(0, W + 40, 40)]
            d.lines(veil, col, False, pts, 40)
        img.blit(veil, (0, 0))
    elif extra not in ("rain", "storm", "city"):
        sun = (760, 260) if extra == "sunrise" else (760, 140)
        halo = pygame.Surface((300, 300), pygame.SRCALPHA)
        for r in range(150, 46, -8):
            d.circle(halo, (255, 244, 200, 10), (150, 150), r)
        img.blit(halo, (sun[0] - 150, sun[1] - 150))
        d.circle(img, mix(low, (255, 250, 210), 0.7), sun, 46)
        for x, y in ((150, 90), (430, 130), (600, 70)):  # облака
            if extra in ("", "petals", "leaves", "sea", "sakura", "snow"):
                for dx, dy, r in ((0, 0, 26), (30, -10, 32), (62, 2, 24), (30, 10, 26)):
                    d.circle(img, mix(low, (255, 255, 255), 0.75), (x + dx, y + dy), r)
    for layer, base in ((0, 300), (1, 360)):
        pts = [(0, H)]
        for x in range(0, W + 120, 120):
            pts.append((x, base - rng.randrange(20, 130 - layer * 50)))
        pts.append((W, H))
        d.polygon(img, mix(low, hills, 0.55 + layer * 0.45), pts)
    if extra == "city":
        for x in range(0, W, 62):
            tall = rng.randrange(70, 220)
            d.rect(img, shade(hills, 0.8), (x, 392 - tall, 54, tall))
            for wx in range(x + 8, x + 48, 14):
                for wy in range(398 - tall, 372, 18):
                    if rng.random() < 0.45:
                        img.fill((255, 214, 120), (wx, wy, 6, 8))
    elif extra == "volcano":
        d.polygon(img, shade(hills, 0.8), [(120, 392), (290, 150), (350, 150), (520, 392)])
        d.polygon(img, (255, 120, 40), [(290, 150), (350, 150), (336, 172), (322, 160), (318, 250), (306, 166)])
        for n in range(9):
            d.circle(img, mix(top, (90, 80, 80), 0.6), (320 + n * 16, 128 - n * 12), 16 + n * 3)
    elif extra in ("leaves", "sakura", "fireflies", "rain"):
        for x in range(20, W, 74):
            h = rng.randrange(50, 110)
            leaf = {"leaves": rng.choice(((214, 110, 36), (196, 60, 34), (230, 170, 40))),
                    "sakura": rng.choice(((255, 170, 196), (246, 144, 180))),
                    "fireflies": (16, 40, 30), "rain": (46, 66, 54)}[extra]
            d.rect(img, shade(hills, 0.55), (x - 5, 394 - h, 10, h))
            for dx, dy, r in ((0, -h, 30), (-20, -h + 20, 22), (20, -h + 20, 22)):
                d.circle(img, leaf, (x + dx, 390 + dy), r)
    img.fill(ground, (0, 390, W, H - 390))
    if extra == "sea":
        img.fill((46, 130, 184), (0, 360, W, 34))
        for _ in range(60):
            x, y = rng.randrange(W), rng.randrange(364, 390)
            d.line(img, (170, 214, 236), (x, y), (x + rng.randrange(10, 34), y), 2)
    for _ in range(50):
        x, y = rng.randrange(W), rng.randrange(398, H)
        d.ellipse(img, shade(ground, 0.9), (x, y, rng.randrange(20, 90), rng.randrange(4, 12)))
    # танк на переднем плане, вид сбоку
    body, dark = shade(hills, 0.75), (26, 28, 26)
    d.rect(img, dark, (560, 400, 330, 62), border_radius=30)
    for x in range(592, 880, 46):
        d.circle(img, shade(hills, 0.5), (x, 431), 21)
        d.circle(img, dark, (x, 431), 7)
    d.polygon(img, body, [(550, 402), (590, 362), (850, 362), (900, 402)])
    d.polygon(img, shade(body, 1.18), [(650, 362), (676, 316), (782, 316), (818, 362)])
    d.rect(img, body, (470, 330, 200, 15))
    d.rect(img, dark, (452, 326, 30, 23))
    d.line(img, dark, (770, 316), (796, 240), 3)
    if extra in ("snow", "sparks", "petals"):
        col = {"snow": (245, 248, 255), "sparks": (255, 190, 70), "petals": (255, 190, 210)}[extra]
        for _ in range(170):
            d.circle(img, col, (rng.randrange(W), rng.randrange(H)), rng.choice((1, 2, 2, 3)))
    elif extra in ("rain", "storm"):
        for _ in range(230):
            x, y = rng.randrange(W), rng.randrange(H)
            d.line(img, (170, 196, 226), (x, y), (x - 6, y + 18), 1)
        if extra == "storm":
            for x in (220, 640):
                d.lines(img, (255, 250, 190), False, [(x, 0), (x - 26, 80), (x + 6, 92), (x - 34, 190),
                                                      (x - 12, 196), (x - 40, 290)], 4)
    elif extra in ("fireflies", "leaves", "sakura"):
        cols = {"fireflies": ((230, 255, 120),), "leaves": ((224, 120, 40), (200, 70, 34), (236, 176, 48)),
                "sakura": ((255, 184, 206), (255, 220, 232))}[extra]
        for _ in range(90):
            x, y, col = rng.randrange(W), rng.randrange(80, H), rng.choice(cols)
            if extra == "fireflies":
                glow = pygame.Surface((20, 20), pygame.SRCALPHA)
                d.circle(glow, col + (60,), (10, 10), 9)
                d.circle(glow, col, (10, 10), 3)
                img.blit(glow, (x, y))
            else:
                d.ellipse(img, col, (x, y, rng.randrange(6, 12), rng.randrange(4, 7)))
    return img


def make_logo(size):
    """значок игры: овраг и танк на щите"""
    img = pygame.Surface((512, 512), pygame.SRCALPHA)
    d = pygame.draw
    d.rect(img, (26, 34, 30), (0, 0, 512, 512), border_radius=96)
    d.polygon(img, (232, 190, 70), [(60, 60), (452, 60), (440, 310), (256, 470), (72, 310)])
    d.polygon(img, (66, 92, 62), [(84, 84), (428, 84), (418, 300), (256, 440), (94, 300)])
    d.polygon(img, (44, 62, 44), [(94, 300), (180, 250), (256, 370), (332, 250), (418, 300), (256, 440)])
    d.rect(img, (24, 26, 24), (130, 236, 252, 66), border_radius=32)
    for x in range(164, 370, 46):
        d.circle(img, (190, 196, 170), (x, 269), 17)
    d.polygon(img, (222, 226, 200), [(124, 238), (160, 204), (356, 204), (392, 238)])
    d.rect(img, (240, 242, 220), (190, 150, 110, 56), border_radius=22)
    d.rect(img, (240, 242, 220), (290, 164, 130, 22))
    d.rect(img, (232, 190, 70), (404, 156, 26, 38))
    return img if size == 512 else pygame.transform.smoothscale(img, (size, size))


# магазин товаров: (раздел, название)
SHOP_CATS = (("supply", "Припасы"), ("boost", "Усилители"), ("chests", "Сундуки"), ("silver", "Серебро"),
             ("xp", "Опыт"), ("camo", "Окраски"), ("avatars", "Аватарки"), ("bgs", "Фоны"))
# наборы (сколько, цена в золоте): чем больше набор, тем выгоднее
SILVER_PACKS = ((10000, 20), (20000, 38), (50000, 90), (100000, 170), (250000, 400), (500000, 750),
                (1000000, 1400), (2500000, 3200))
FREE_PACKS = ((500, 8), (1000, 15), (2000, 28), (5000, 65), (10000, 120), (20000, 220), (50000, 500))
TANK_PACKS = ((1000, 6), (5000, 28), (10000, 50), (25000, 115))  # дешевле свободного: только на один танк
# усилитель: (ключ в сохранении, название, наборы (боёв, цена))
BOOSTERS = (("double_xp", "Двойной опыт", ((1, 12), (5, 50), (10, 90), (25, 200), (50, 350))),
            ("boost_silver", "Двойное серебро", ((1, 15), (5, 60), (10, 110), (25, 250), (50, 450))),
            ("boost_free", "Двойной свободный опыт", ((1, 8), (5, 35), (10, 60))),
            ("triple_xp", "Тройной опыт", ((1, 20), (5, 80))))
SHOP_AREA = pygame.Rect(0, 118, W, H - 118)  # прокручиваемая часть магазина
MONEY_NAMES = {"gold": "%d зол.", "silver": "%d сер.", "tokens": "%d жет."}
MONEY_COLORS = {"gold": (150, 118, 40), "silver": (92, 104, 118), "tokens": (60, 112, 128)}


def in_silver(gold):  # та же цена серебром и жетонами
    return gold * 300


def in_tokens(gold):
    return gold * 2


SUPPLY_PACK = 10  # припасы продаются по десять штук со скидкой 20%


# скорость снаряда по виду танка (единиц в секунду; 1 единица на экране характеристик = 0.4 м)
SHELL_SPEEDS = {"l": 2000, "w": 2000, "m": 1900, "h": 1800, "t": 2200, "a": 1600}


def shell_speed(spec):
    return 1400 if spec.get("splash") else SHELL_SPEEDS[spec["kind"]]


def arty_flight(d):
    """сколько секунд летит навесной снаряд арты"""
    return 0.4 + d / 4500


def open_many(save, rank, count):
    """несколько сундуков сразу, серебро, золото и опыт складываются в одну строку"""
    before = save["silver"], save["gold"], save["free_xp"], save["tank_xp"].get(save["tank_id"], 0)
    lines = []
    for _ in range(count):
        lines += [line for line in open_chest(save, rank) if not line.startswith("+")]
    lines.sort(key=lambda line: not line.startswith("ТАНК"))  # танки показываются первыми
    silver, gold, free = save["silver"] - before[0], save["gold"] - before[1], save["free_xp"] - before[2]
    xp = save["tank_xp"].get(save["tank_id"], 0) - before[3]
    total = ["+%d серебра" % silver]
    if gold:
        total.append("+%d золота" % gold)
    if free:
        total.append("+%d свободного опыта" % free)
    if xp:
        total.append("+%d опыта на %s" % (xp, CLASSES[BY_ID[save["tank_id"]]]["name"]))
    return total + lines


def locked_looks(save):
    """всё оформление, которого у игрока ещё нет"""
    out = [("avatars", n) for n in range(len(AVATARS)) if not has_look(save, "avatars", n)]
    out += [("bgs", n) for n in range(len(BACKDROPS)) if not has_look(save, "bgs", n)]
    return out + [("camos", n) for n, have in enumerate(save["camos"]) if not have]


def themed_chest(save, kind):
    if kind == "silver":
        n = random.randrange(15000, 60001, 500)
        save["silver"] += n
        return ["+%d серебра" % n]
    if kind == "xp":
        n = random.randrange(1500, 6001, 50)
        save["free_xp"] += n
        return ["+%d свободного опыта" % n]
    if kind == "look":
        pool = locked_looks(save)
        group, n = random.choice(pool)
        if group == "camos":
            save["camos"][n] = True
            return ["Окраска: " + CAMOS[n][0]]
        save[group].append(n)
        names = AVATARS if group == "avatars" else BACKDROPS
        return ["%s: %s!" % ("Аватарка" if group == "avatars" else "Фон профиля", names[n][0])]
    if kind == "tank":
        pool = [c for c in CLASSES if c["cat"] and c["id"] not in save["garage"]]
        if pool and random.random() < 0.35:
            return [give_tank(save, random.choice(pool)["id"])]
        save["silver"] += 150000
        return ["+150000 серебра"]
    got = {}
    for _ in range(15):
        key = random.choice(list(GEAR))
        got[key] = got.get(key, 0) + 1
        save["stock"][key] = save["stock"].get(key, 0) + 1
    return ["%s ×%d" % (GEAR[key][0], n) for key, n in sorted(got.items(), key=lambda kv: -kv[1])]


def open_chest(save, rank=0):
    """rank: 0 обычный, 1 недельный, 2 большой недельный. Награда и шанс на танк растут"""
    items = []
    if random.random() < (0.05, 0.15, 0.30)[rank]:
        pool = [c for c in CLASSES if c["cat"] and c["id"] not in save["garage"]]
        if pool:
            items.append(give_tank(save, random.choice(pool)["id"]))
        else:
            save["silver"] += 50000
            items.append("Все танки уже есть: +50000 серебра")
    silver = random.randrange(2000, 9000, 250) * (1, 4, 9)[rank]
    save["silver"] += silver
    items.append("+%d серебра" % silver)
    if rank:
        gold = random.randrange(60, 160, 10) * (1, 3)[rank - 1]
        save["gold"] += gold
        items.append("+%d золота" % gold)
    for kind, names, label, chance in (("avatars", AVATARS, "Аватарка", (0.25, 0.5, 0.8)),
                                       ("bgs", BACKDROPS, "Фон профиля", (0.15, 0.35, 0.65))):
        pool = [n for n in range(len(names)) if not has_look(save, kind, n)]
        if pool and random.random() < chance[rank]:
            n = random.choice(pool)
            save[kind].append(n)
            items.append("%s: %s!" % (label, names[n][0]))
    bonus = random.choice(("free", "free", "gold", "tank_xp", "camo"))
    camos = [i for i, have in enumerate(save["camos"]) if not have]
    if bonus == "camo" and camos:
        i = random.choice(camos)
        save["camos"][i] = True
        items.append("Окраска: " + CAMOS[i][0])
    elif bonus == "free":
        n = random.randrange(100, 500, 25) * (1, 3, 6)[rank]
        save["free_xp"] += n
        items.append("+%d свободного опыта" % n)
    elif bonus == "tank_xp":
        n = random.randrange(400, 1600, 50) * (1, 3, 6)[rank]
        tid = save["tank_id"]
        save["tank_xp"][tid] = save["tank_xp"].get(tid, 0) + n
        items.append("+%d опыта на %s" % (n, CLASSES[BY_ID[tid]]["name"]))
    else:
        n = random.randrange(20, 105, 5)
        save["gold"] += n
        items.append("+%d золота" % n)
    return items


# название, разброс ботов, перезарядка врагов, урон врагов
DIFFS = [("Легко", 0.17, 1.35, 0.8), ("Норма", 0.09, 1.1, 1.0), ("Сложно", 0.035, 1.0, 1.3)]
CAMOS = [("Штатный", 0, (86, 150, 120)), ("Песчаный", 300, (196, 170, 108)),
         ("Зимний", 500, (200, 210, 216)), ("Ночной", 800, (78, 86, 128)),
         ("Алый", 1500, (176, 66, 84)), ("Золотой", 3000, (232, 190, 58)),
         ("Лесной", 900, (92, 122, 66)), ("Пустынные пятна", 900, (200, 172, 112)),
         ("Городской", 1200, (142, 146, 150)), ("Зимние пятна", 1200, (222, 228, 230)),
         ("Тигр", 1800, (214, 146, 52)), ("Цифра лес", 2000, (100, 124, 84)),
         ("Цифра море", 2000, (84, 122, 150)), ("Осколки", 2200, (150, 140, 108)),
         ("Лава", 3500, (74, 56, 56)), ("Неон", 4000, (48, 50, 76))]
# рисунок каждой окраски и два его цвета
CAMO_STYLE = [None, ("blobs", (172, 146, 92), (222, 200, 148)), ("blobs", (242, 246, 250), (140, 156, 170)),
              ("stripes", (48, 52, 90), (110, 122, 170)), ("stripes", (116, 32, 52), (226, 116, 108)),
              ("shine", (176, 134, 34), (255, 236, 150)), ("blobs", (48, 72, 40), (130, 104, 64)),
              ("blobs", (150, 112, 68), (232, 214, 164)), ("blocks", (86, 90, 98), (206, 208, 208)),
              ("blobs", (130, 146, 156), (92, 104, 112)), ("tiger", (38, 30, 26), (240, 188, 92)),
              ("pixels", (50, 72, 44), (150, 160, 112)), ("pixels", (38, 62, 96), (150, 188, 204)),
              ("splinter", (86, 66, 48), (104, 120, 74)), ("cracks", (255, 110, 30), (255, 208, 70)),
              ("neon", (50, 240, 220), (245, 70, 200))]


def camo_color(index):
    """цвет с номером рисунка: так картинка танка знает, что на нём нарисовать"""
    return CAMOS[index][2] + (index,) if index else CAMOS[index][2]


def camo_pattern(index, size, base):
    """лист краски с рисунком; рисуется вдвое крупнее и сглаживается"""
    style, one, two = CAMO_STYLE[index]
    big = size * 2
    img = pygame.Surface((big, big), pygame.SRCALPHA)
    img.fill(base)
    rng = random.Random(index * 977)
    d = pygame.draw
    u = big / 16
    spot = lambda: (rng.uniform(0, big), rng.uniform(0, big))
    if style == "blobs":
        for color, count in ((one, 26), (two, 18)):
            for _ in range(count):
                x, y = spot()
                for _ in range(4):
                    d.circle(img, color, (int(x + rng.uniform(-u, u)), int(y + rng.uniform(-u, u))),
                             int(rng.uniform(0.45, 0.95) * u))
    elif style == "stripes":
        for k in range(-10, 20, 3):
            d.line(img, one, (k * u * 1.2, 0), (k * u * 1.2 + big * 0.5, big), int(u * 1.1))
            d.line(img, two, (k * u * 1.2 + u * 1.3, 0), (k * u * 1.2 + u * 1.3 + big * 0.5, big), int(u * 0.3))
    elif style == "tiger":
        for _ in range(46):
            x, y = spot()
            long, wide = rng.uniform(1.4, 3.4) * u, rng.uniform(0.25, 0.55) * u
            d.polygon(img, one, [(x, y - long), (x + wide, y), (x + wide * 0.3, y + long), (x - wide, y + u * 0.3)])
        for _ in range(16):
            x, y = spot()
            d.line(img, two, (x, y - u), (x + u * 0.4, y + u), int(u * 0.3))
    elif style in ("pixels", "blocks"):
        cell = int(u * (0.75 if style == "pixels" else 1.4))
        for color, count in ((one, 80 if style == "pixels" else 30), (two, 56 if style == "pixels" else 22)):
            for _ in range(count):
                x, y = rng.randrange(0, big, cell), rng.randrange(0, big, cell)
                for _ in range(5 if style == "pixels" else 2):
                    img.fill(color, (x, y, cell, cell))
                    x, y = x + rng.choice((-cell, 0, cell)), y + rng.choice((-cell, 0, cell))
    elif style == "splinter":
        for color in (one, two) * 14:
            x, y = spot()
            d.polygon(img, color, [(x + rng.uniform(-4, 4) * u, y + rng.uniform(-3, 3) * u) for _ in range(3)])
    elif style == "cracks":
        for _ in range(34):
            x, y = spot()
            pts = [(x, y)]
            for _ in range(4):
                x, y = x + rng.uniform(-2, 2) * u, y + rng.uniform(-2, 2) * u
                pts.append((x, y))
            d.lines(img, one, False, pts, int(u * 0.45))
            d.lines(img, two, False, pts, max(2, int(u * 0.14)))
    elif style == "neon":
        for k in range(1, 16, 3):
            d.line(img, one, (0, k * u), (big, k * u + u * 2), max(2, int(u * 0.22)))
            d.line(img, two, (k * u, 0), (k * u - u * 2, big), max(2, int(u * 0.22)))
    else:  # блеск
        for k in range(-8, 24, 5):
            d.line(img, one, (k * u, 0), (k * u - big * 0.4, big), int(u * 2))
            d.line(img, two, (k * u + u * 1.6, 0), (k * u + u * 1.6 - big * 0.4, big), int(u * 0.6))
    return pygame.transform.smoothscale(img, (size, size))


def paint_camo(surf, index, color, tone, zoom=1):
    """накладывает рисунок только на крашеные части, гусеницы и контуры остаются"""
    size = surf.get_width()
    for k in (1.0, 0.68, 0.5):
        body = shade(color, k * tone) if k != 0.5 else shade(color, 0.5)
        mask = pygame.mask.from_threshold(surf, body, (2, 2, 2, 255))
        if not mask.count():
            continue
        sheet = camo_pattern(index, size // zoom, color)
        sheet = pygame.transform.scale(sheet, (size, size))
        level = int(clamp(255 * k * tone, 0, 255))
        sheet.fill((level, level, level), special_flags=pygame.BLEND_RGB_MULT)
        mask.to_surface(surf, setsurface=sheet, unsetcolor=None)
MODES = [("capture", "Захват", "Удержите центр или уничтожьте всех. 5 на 5"),
         ("team", "Командный бой", "Танки возрождаются. Первые 12 побед"),
         ("ffa", "Каждый за себя", "Восемь танков. Первый до 6 побед"),
         ("waves", "Выживание", "Втроём против 8 волн врагов"),
         ("boss", "Босс", "Ваш отряд против Колосса"),
         ("revive", "Возрождение", "3 жизни, капли крови и усиления. 5 на 5")]
MAPS = [
    dict(name="Овраг", ground=(114, 126, 80), rock=(128, 130, 122), leaf=((52, 90, 42), (68, 108, 48), (86, 126, 56)),
         gen=((ROCK, 14, 3), (CRATE, 8, 3), (BUSH, 14, 5), (WATER, 3, 7))),
    dict(name="Пески", ground=(194, 164, 106), rock=(170, 124, 84), leaf=((104, 122, 54), (130, 142, 66), (156, 158, 80)),
         gen=((ROCK, 22, 4), (CRATE, 6, 3), (BUSH, 9, 4), (WATER, 1, 8))),
    dict(name="Стужа", ground=(208, 216, 222), rock=(136, 150, 168), leaf=((60, 96, 90), (120, 156, 150), (226, 236, 240)),
         gen=((ROCK, 13, 3), (CRATE, 7, 3), (BUSH, 12, 5), (ICE, 7, 12))),
    dict(name="Руины", ground=(120, 116, 108), rock=(150, 110, 92), leaf=((78, 92, 52), (96, 108, 60), (118, 126, 70)),
         gen=((ROCK, 20, 5), (CRATE, 18, 3), (BUSH, 6, 3))),
    dict(name="Лес", ground=(96, 116, 68), rock=(112, 112, 100), leaf=((34, 72, 34), (48, 92, 42), (70, 108, 46)),
         gen=((ROCK, 7, 3), (CRATE, 3, 2), (BUSH, 16, 7), (WATER, 1, 6)),
         features=("forest", "forest", "forest", "lake", "ridge", "river")),
    dict(name="Болото", ground=(104, 108, 76), rock=(108, 116, 104), leaf=((74, 96, 46), (98, 118, 54), (134, 138, 70)),
         gen=((ROCK, 6, 3), (CRATE, 4, 2), (BUSH, 14, 6), (WATER, 7, 8)),
         features=("lake", "lake", "lake", "forest", "village", "river")),
    dict(name="Городок", ground=(138, 134, 118), rock=(134, 126, 116), leaf=((62, 96, 46), (82, 112, 52), (104, 128, 60)),
         gen=((ROCK, 4, 2), (CRATE, 9, 3), (BUSH, 8, 4)),
         features=("village", "village", "village", "village", "ridge", "forest")),
]
# крупные детали карты: на каждый бой берётся случайный набор из списка темы
FEATURES = ("village", "ridge", "forest", "lake", "river")
# ключ, название, описание, награда, проверка
AWARDS = [
    ("first", "Боевое крещение", "Уничтожьте первый танк", 50, lambda s: s["kills"] >= 1),
    ("k25", "Охотник", "Уничтожьте 25 танков", 200, lambda s: s["kills"] >= 25),
    ("k150", "Гроза полигона", "Уничтожьте 150 танков", 800, lambda s: s["kills"] >= 150),
    ("w10", "Бывалый", "Победите 10 раз", 250, lambda s: s["wins"] >= 10),
    ("w50", "Легенда", "Победите 50 раз", 1000, lambda s: s["wins"] >= 50),
    ("dmg", "Крупный калибр", "4000 урона за бой", 300, lambda s: s["best_dmg"] >= 4000),
    ("ace", "Ас", "5 танков за один бой", 300, lambda s: s["best_kills"] >= 5),
    ("rico", "Скользкий угол", "Получите 20 рикошетов", 200, lambda s: s["ricochets"] >= 20),
    ("wave", "Несгибаемый", "Дойдите до 6-й волны", 300, lambda s: s["best_wave"] >= 6),
    ("boss", "Великаноборец", "Победите Колосса", 400, lambda s: s["boss_kills"] >= 1),
    ("garage", "Вершина ветки", "Купите танк X уровня", 3000,
     lambda s: any(CLASSES[BY_ID[t]]["tier"] == 10 for t in s["garage"])),
]
AMMO = [("ОБЫЧНЫЙ", (255, 246, 200)), ("БРОНЕБОЙ", (120, 220, 255)), ("ФУГАС", (255, 130, 60))]
try:
    FOLDER = os.path.dirname(os.path.abspath(__file__))
except NameError:
    FOLDER = os.getcwd()
_private = os.environ.get("ANDROID_PRIVATE")
if _private and "P4A_BOOTSTRAP" in os.environ:
    # собранный APK: папка игры стирается при каждом обновлении, сохранения держим выше неё.
    # Пути не сравниваем: /data/user/0/... и /data/data/... это одна и та же папка.
    FOLDER = _private
SAVE = os.path.join(FOLDER, "ovrag_save.json")  # сохранение прошлых версий
ACCOUNTS_FILE = os.path.join(FOLDER, "ovrag_accounts.json")
ACCOUNTS = None
VERSION = "12.5"  # после обновления игра один раз просит войти заново


class CloudError(Exception):
    def __init__(self, reason, offline=False):
        super().__init__(reason)
        self.offline = offline  # не дозвонились до сервера (иначе сервер ответил отказом)

    def text(self):
        reason = str(self)[:80]
        return "Нет связи с интернетом (%s)" % reason if self.offline else "Game Jolt: " + reason


class Cloud:
    """копия аккаунта в хранилище Game Jolt: переживает удаление игры.
    Всё шифруется паролем игрока до отправки. Без ключей (cloud_keys.py) выключено."""

    URL = "https://api.gamejolt.com/api/game/v1_2/data-store/"

    def __init__(self):
        try:
            import cloud_keys
            self.game, self.key = str(cloud_keys.GAME_ID).strip(), str(cloud_keys.PRIVATE_KEY).strip()
        except (ImportError, AttributeError):
            self.game = self.key = ""
        self.on = bool(self.game and self.key)
        self.jobs, self.busy = {}, threading.Condition()
        if self.on:
            threading.Thread(target=self.worker, daemon=True).start()

    def request(self, action, params):
        import ssl
        import urllib.parse
        import urllib.request
        query = {"game_id": self.game, "format": "json"}
        body = None
        if action == "set":  # данные длинные: POST, в подпись входят поля по алфавиту
            body = urllib.parse.urlencode(params).encode("ascii")
        else:  # чтение и удаление: обычный GET
            query.update(params)
        url = self.URL + (action + "/" if action else "") + "?" + urllib.parse.urlencode(query)
        signed = url + ("".join(k + params[k] for k in sorted(params)) if body else "") + self.key
        url += "&signature=" + hashlib.sha1(signed.encode("utf-8")).hexdigest()
        try:
            # в APK Python не видит сертификаты Android: сборка кладёт свой список рядом с игрой
            bundle = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cacert.pem")
            context = ssl.create_default_context(cafile=bundle if os.path.exists(bundle) else None)
            with urllib.request.urlopen(url, body, timeout=8, context=context) as answer:
                return json.loads(answer.read().decode("utf-8"))["response"]
        except OSError as error:
            raise CloudError(str(getattr(error, "reason", error)), offline=True)
        except (ValueError, KeyError) as error:
            raise CloudError("bad answer: %s" % error)

    @staticmethod
    def slot(name):
        return "acc_" + hashlib.sha256(name.lower().encode("utf-8")).hexdigest()[:40]

    def fetch(self, name):
        """зашифрованный пакет или None, если такого аккаунта нет"""
        answer = self.request("", {"key": self.slot(name)})
        if str(answer.get("success")).lower() == "true":
            try:
                return json.loads(answer["data"])
            except (KeyError, TypeError, ValueError) as error:
                raise CloudError(str(error))
        if "no item" in str(answer.get("message", "")).lower():
            return None
        raise CloudError(str(answer.get("message")))

    @staticmethod
    def keys(password, salt):
        both = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt), 60000, 64)
        return both.hex()

    @staticmethod
    def crypt(key, nonce, data):
        stream = b"".join(hmac.new(key, nonce + n.to_bytes(4, "big"), "sha256").digest()
                          for n in range(len(data) // 32 + 1))
        return bytes(a ^ b for a, b in zip(data, stream))

    def seal(self, key_hex, salt, payload):
        key, nonce = bytes.fromhex(key_hex), os.urandom(16)
        secret = self.crypt(key[:32], nonce, zlib.compress(payload.encode("utf-8"), 9))
        return json.dumps({"salt": salt, "nonce": nonce.hex(), "data": base64.b64encode(secret).decode("ascii"),
                           "tag": hmac.new(key[32:], nonce + secret, "sha256").hexdigest()})

    def open(self, key_hex, pack):
        """расшифрованный словарь или None, если пароль не тот или пакет испорчен"""
        try:
            key, nonce = bytes.fromhex(key_hex), bytes.fromhex(pack["nonce"])
            secret = base64.b64decode(pack["data"])
            if not hmac.compare_digest(hmac.new(key[32:], nonce + secret, "sha256").hexdigest(), pack["tag"]):
                return None
            return json.loads(zlib.decompress(self.crypt(key[:32], nonce, secret)).decode("utf-8"))
        except (ValueError, KeyError, TypeError, zlib.error):
            return None

    # отправка идёт в фоне, чтобы игра не замирала
    def push(self, name, key_hex, salt, payload, fresh=False):
        with self.busy:
            waiting = self.jobs.get(name.lower())
            self.jobs[name.lower()] = (name, key_hex, salt, payload, fresh or bool(waiting and waiting[4]))
            self.busy.notify()

    def remove(self, name):
        with self.busy:
            self.jobs.pop(name.lower(), None)
        self.request("remove", {"key": self.slot(name)})

    def send(self, name, key_hex, salt, payload, fresh):
        old = None if fresh else self.fetch(name)
        if old is not None:
            stored = self.open(key_hex, old)
            if stored is None or stored.get("rev", 0) > json.loads(payload)["rev"]:
                return  # чужой пароль или в облаке прогресс новее: не затираем
        self.request("set", {"key": self.slot(name), "data": self.seal(key_hex, salt, payload)})

    def worker(self):
        while True:
            with self.busy:
                while not self.jobs:
                    self.busy.wait()
            time.sleep(2)  # несколько изменений подряд уходят одним запросом
            with self.busy:
                jobs, self.jobs = list(self.jobs.values()), {}
            for job in jobs:
                try:
                    self.send(*job)
                except CloudError:
                    with self.busy:  # нет сети: повторим позже
                        self.jobs.setdefault(job[0].lower(), job)
                    time.sleep(20)


def upgrade_save(old=None):
    """полное сохранение: значения по умолчанию плюс перенос из прошлых версий"""
    data = dict(silver=1000, gold=20, free_xp=0, wins=0, battles=0, damage=0, diff=1, mode=0, map=0,
                sound=True, music=True, fx=True, fps=False, autoaim=True, xp=0, camo=0, kills=0, ricochets=0,
                best_dmg=0, best_kills=0, best_wave=0, boss_kills=0, camos=[], awards=[],
                tank_id="ms1", garage=[], researched=[], mods={}, tank_xp={}, equip={}, equip_owned={},
                crew={}, daily={}, res_mods={}, moe={}, marks={}, chests=0, spotted=0, q={}, gear=list(DEFAULT_GEAR),
                load={}, owned_mods={}, away={}, avatar=0, bg=0, avatars=[], bgs=[], tstats={}, stock={},
                double_xp=0, triple_xp=0, boost_silver=0, boost_free=0, tokens=30)
    data.update(old or {})
    data["gear"] = [k for k in data["gear"] if k in GEAR][:GEAR_SLOTS]
    if "st" not in data:  # раньше рекорды считались со всех режимов: начинаем заново
        data.update(st={}, best_dmg=0, best_kills=0)
    if "coins" in data:  # монеты и траты из 2.0 возвращаются серебром
        spent = data.pop("coins")
        for up in data.pop("up", []):
            spent += sum(150 * n * (n + 1) // 2 for n in up.values())
        for have, price in zip(data.pop("owned", []), (0, 0, 0, 600, 1200, 2200, 4000)):
            spent += price if have else 0
        data["silver"] += spent * 3
        data.pop("tank", None)
    old_keys = {"gun": ("g1", "g2"), "gun1": ("g1",), "gun2": ("g2",), "turret": ("t1",), "engine": ("e1", "e2"),
                "tracks": ("r1",)}
    for tid, mods in data["mods"].items():
        data["mods"][tid] = sorted({new for m in mods for new in old_keys.get(m, (m,))})
        data["res_mods"].setdefault(tid, list(data["mods"][tid]))
    for store in (data["mods"], data["res_mods"]):  # у танка остаются только его модули
        for tid, mods in store.items():
            if tid in BY_ID:
                store[tid] = [m for m in mods if m in all_modules(CLASSES[BY_ID[tid]])]
    for tid, mods in data["mods"].items():  # купленные модули помнятся, даже если сняты
        data["owned_mods"][tid] = sorted(set(data["owned_mods"].get(tid, [])) | set(mods))
        data["mods"][tid] = top_mods(mods)
    data["garage"] = [t for t in data["garage"] if t in BY_ID]
    data["researched"] = [t for t in data["researched"] if t in BY_ID]
    for key in [line[0][0][0] for line in LINES]:
        if key not in data["garage"]:
            data["garage"].append(key)
    for key in data["garage"]:
        if key not in data["researched"]:
            data["researched"].append(key)
    if data["tank_id"] not in data["garage"]:
        data["tank_id"] = "ms1"
    data.pop("stars", None)
    data["awards"] = [a for a in data["awards"] if a in [x[0] for x in AWARDS]]
    data["camos"] += [i == 0 for i in range(len(data["camos"]), len(CAMOS))]
    return data


def read_json(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


class Accounts:
    """аккаунты на устройстве: имя, пароль (хранится только хеш) и отдельный прогресс"""

    def __init__(self):
        self.data = {"last": None, "accounts": {}}
        stored = read_json(ACCOUNTS_FILE)
        if stored is None and os.path.exists(ACCOUNTS_FILE):
            os.replace(ACCOUNTS_FILE, ACCOUNTS_FILE + ".broken")
        elif stored:
            self.data = stored
        self.current = None
        self.cloud = Cloud()
        last = self.data.get("last")
        if last in self.data["accounts"] and self.data.get("version") == VERSION:
            self.current = last
            acc = self.data["accounts"][last]
            acc["save"] = upgrade_save(acc["save"])
            self.upload(last)  # досылаем то, что не успело уйти в прошлый раз

    def stamp(self):
        """растит номер версии прогресса, если он изменился, и ставит отправку в облако"""
        acc = self.data["accounts"].get(self.current)
        if not acc:
            return
        mark = hashlib.sha1(json.dumps([acc["save"], acc["hash"]], sort_keys=True).encode("utf-8")).hexdigest()
        if mark != acc.get("mark"):
            acc["mark"], acc["rev"] = mark, acc.get("rev", 0) + 1
            self.upload(self.current)

    def payload(self, name):
        acc = self.data["accounts"][name]
        return json.dumps({"name": name, "created": acc["created"], "rev": acc.get("rev", 0), "save": acc["save"]})

    def upload(self, name, fresh=False):
        acc = self.data["accounts"][name]
        if self.cloud.on and acc.get("ckey"):
            self.cloud.push(name, acc["ckey"], acc["csalt"], self.payload(name), fresh)

    def link(self, name, password):
        """запоминает ключ шифрования облачной копии (пароль на диск не пишется)"""
        acc = self.data["accounts"][name]
        acc["csalt"] = os.urandom(16).hex()
        acc["ckey"] = Cloud.keys(password, acc["csalt"])

    def write(self):
        self.stamp()
        try:
            with open(ACCOUNTS_FILE + ".tmp", "w", encoding="utf-8") as f:
                json.dump(self.data, f, ensure_ascii=False)
            os.replace(ACCOUNTS_FILE + ".tmp", ACCOUNTS_FILE)
            return True
        except OSError:
            return False

    def names(self):
        return sorted(self.data["accounts"])

    def save(self):
        return self.data["accounts"][self.current]["save"]

    @staticmethod
    def digest(password, salt):
        return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt), 60000).hex()

    def set_password(self, acc, password):
        acc["salt"] = os.urandom(16).hex()
        acc["hash"] = self.digest(password, acc["salt"])

    def check(self, name, password):
        acc = self.data["accounts"].get(name)
        return bool(acc) and self.digest(password, acc["salt"]) == acc["hash"]

    def register(self, name, password, repeat):
        name = name.strip()
        if not 2 <= len(name) <= 14:
            return "Имя: от 2 до 14 символов"
        if name.lower() in (n.lower() for n in self.data["accounts"]):
            return "Такое имя уже занято"
        if len(password) < 4:
            return "Пароль: минимум 4 символа"
        if password != repeat:
            return "Пароли не совпадают"
        if self.cloud.on:
            try:
                if self.cloud.fetch(name) is not None:
                    return "Такое имя уже занято"
            except CloudError as error:
                return error.text()
        old = None if self.data["accounts"] else read_json(SAVE)
        acc = {"created": str(datetime.date.today()), "save": upgrade_save(old)}
        self.set_password(acc, password)
        self.data["accounts"][name] = acc
        self.current = self.data["last"] = name
        self.data["version"] = VERSION
        self.link(name, password)
        if not self.write():
            return "Не удалось записать файл. Проверьте доступ к памяти"
        if old:  # прогресс переходит первому аккаунту только один раз
            try:
                os.replace(SAVE, SAVE + ".old")
            except OSError:
                pass
        return None

    def login(self, name, password):
        """вход по имени и паролю: из памяти телефона или из облака"""
        name = name.strip()
        if not name:
            return "Имя: от 2 до 14 символов"
        local = next((n for n in self.data["accounts"] if n.lower() == name.lower()), None)
        known = local is not None and self.check(local, password)
        pack = stored = None
        if self.cloud.on:
            try:
                pack = self.cloud.fetch(name)
            except CloudError as error:
                if not known:
                    return error.text()
            if pack:
                key = Cloud.keys(password, str(pack.get("salt", "")) or "00")
                stored = self.cloud.open(key, pack)
        if not known and stored is None:
            return "Неверный пароль" if local or pack else "Аккаунт не найден"
        if stored is not None and (not known or stored.get("rev", 0) > self.data["accounts"][local].get("rev", 0)):
            local = local or str(stored.get("name", name))[:14]
            acc = {"created": str(stored.get("created", datetime.date.today())), "save": stored["save"],
                   "rev": stored.get("rev", 0)}
            self.set_password(acc, password)
            self.data["accounts"][local] = acc
        acc = self.data["accounts"][local]
        acc["save"] = upgrade_save(acc["save"])
        self.current = self.data["last"] = local
        self.data["version"] = VERSION
        if stored is not None:  # ключ уже есть в облаке: пользуемся им
            acc["csalt"], acc["ckey"] = pack["salt"], key
        else:
            self.link(local, password)
        self.write()
        self.upload(local)
        return None

    def logout(self):
        self.current = self.data["last"] = None
        self.write()

    def change_password(self, old, new, repeat):
        if not self.check(self.current, old):
            return "Старый пароль неверен"
        if len(new) < 4:
            return "Пароль: минимум 4 символа"
        if new != repeat:
            return "Пароли не совпадают"
        if self.cloud.on:
            try:
                self.cloud.fetch(self.current)
            except CloudError as error:
                return error.text()
        self.set_password(self.data["accounts"][self.current], new)
        self.link(self.current, new)
        self.write()  # новый хеш поднимет номер прогресса
        self.upload(self.current, fresh=True)  # копию со старым паролем заменяем
        return None

    def delete(self, password):
        if not self.check(self.current, password):
            return "Неверный пароль"
        if self.cloud.on:
            try:
                self.cloud.remove(self.current)
            except CloudError as error:
                return error.text()
        del self.data["accounts"][self.current]
        self.logout()
        return None

    def export(self):
        """файл для переноса на другой телефон; вход в нём по тому же паролю"""
        pack = {"name": self.current, "account": self.data["accounts"][self.current]}
        blob = base64.b64encode(zlib.compress(json.dumps(pack).encode("utf-8")))
        safe = "".join(c for c in self.current if c.isalnum() or c in "_-") or "player"
        path = os.path.join(FOLDER, "ovrag_account_%s.txt" % safe)
        with open(path, "wb") as f:
            f.write(blob)
        return os.path.basename(path)

    def import_files(self):
        try:
            return sorted(n for n in os.listdir(FOLDER) if n.startswith("ovrag_account_") and n.endswith(".txt"))
        except OSError:
            return []

    def import_file(self, filename):
        try:
            with open(os.path.join(FOLDER, filename), "rb") as f:
                pack = json.loads(zlib.decompress(base64.b64decode(f.read())).decode("utf-8"))
            name, acc = str(pack["name"])[:14], pack["account"]
            bytes.fromhex(acc["salt"])
            acc = {"created": str(acc["created"]), "salt": acc["salt"], "hash": str(acc["hash"]),
                   "save": upgrade_save(acc["save"])}
        except (OSError, ValueError, KeyError, TypeError, AttributeError, zlib.error):
            return None
        base, n = name, 2
        while name in self.data["accounts"]:
            name, n = "%s%d" % (base[:12], n), n + 1
        self.data["accounts"][name] = acc
        self.write()
        return name


# ---------------------------------------------------------------- реплеи
REPLAY_STEP, REPLAY_KEEP = 0.2, 10  # шаг записи в секундах и сколько последних боёв хранится


def replay_folder(owner):
    return os.path.join(FOLDER, "ovrag_replays", hashlib.sha1(owner.encode("utf-8")).hexdigest()[:16])


def replay_index(owner):
    """список боёв, новые сверху"""
    stored = read_json(os.path.join(replay_folder(owner), "index.json"))
    return stored if isinstance(stored, list) else []


def replay_write(owner, index):
    """последние бои и избранные остаются, прочие удаляются"""
    keep = [e for i, e in enumerate(index) if i < REPLAY_KEEP or e["fav"]]
    folder = replay_folder(owner)
    path = os.path.join(folder, "index.json")
    try:
        with open(path + ".tmp", "w", encoding="utf-8") as f:
            json.dump(keep, f, ensure_ascii=False)
        os.replace(path + ".tmp", path)
        for e in index:
            if e not in keep:
                os.remove(os.path.join(folder, e["id"] + ".rp"))
    except OSError:
        pass


def replay_add(owner, entry, data):
    try:
        os.makedirs(replay_folder(owner), exist_ok=True)
        entry["id"] = "%d_%d" % (int(time.time() * 1000), random.randrange(10000))
        packed = zlib.compress(json.dumps(data, separators=(",", ":"), ensure_ascii=False).encode("utf-8"), 6)
        with open(os.path.join(replay_folder(owner), entry["id"] + ".rp"), "wb") as f:
            f.write(packed)
    except OSError:
        return
    replay_write(owner, [entry] + replay_index(owner))


def replay_star(owner, rid):
    index = replay_index(owner)
    for e in index:
        if e["id"] == rid:
            e["fav"] = not e["fav"]
    replay_write(owner, index)


def replay_load(owner, rid):
    try:
        with open(os.path.join(replay_folder(owner), rid + ".rp"), "rb") as f:
            return json.loads(zlib.decompress(f.read()).decode("utf-8"))
    except (OSError, ValueError, zlib.error):
        return None


def store_save(data=None):
    if ACCOUNTS and ACCOUNTS.current:
        ACCOUNTS.write()


def clamp(v, a, b):
    return a if v < a else b if v > b else v


def angdiff(a, b):
    return (a - b + math.pi) % (2 * math.pi) - math.pi


def turn_to(cur, goal, step):
    return cur + clamp(angdiff(goal, cur), -step, step)


def shade(color, k):
    return tuple(int(clamp(v * k, 0, 255)) for v in color)


# ---------------------------------------------------------------- звук
class Audio:
    RATE = 22050

    def __init__(self):
        self.ok = False
        self.sound_on = self.music_on = True
        self.sounds, self.tracks = {}, {}
        self.current = None
        try:
            if not pygame.mixer.get_init():
                pygame.mixer.init(self.RATE, -16, 1, 1024)
            self.rate, _, self.channels = pygame.mixer.get_init()
            pygame.mixer.set_num_channels(12)
            pygame.mixer.set_reserved(3)  # музыка, двигатель, гусеницы
            self.build()
            self.ok = True
        except (pygame.error, TypeError, ValueError):
            pass

    def make(self, samples):
        buf = array.array("h", [int(clamp(s, -1, 1) * 32000) for s in samples])
        if self.channels > 1:
            wide = array.array("h", bytes(len(buf) * 2 * self.channels))
            for ch in range(self.channels):
                wide[ch::self.channels] = buf
            buf = wide
        return pygame.mixer.Sound(buffer=buf.tobytes())

    def noise(self, dur, low, vol, thump):
        n, out, y = int(self.rate * dur), [], 0.0
        for i in range(n):
            t = i / self.rate
            env = (1 - i / n) ** 3
            y += (random.uniform(-1, 1) - y) * low
            out.append((y * 1.6 + math.sin(2 * math.pi * (thump - 40 * t) * t)) * env * vol)
        return self.make(out)

    def tone(self, freqs, dur, vol):
        out = []
        for f in freqs:
            n = int(self.rate * dur)
            out += [math.sin(2 * math.pi * f * i / self.rate) * (1 - i / n) * vol for i in range(n)]
        return self.make(out)

    def track(self, melody, bass, step, drums):
        n = int(self.rate * step)
        out = []
        for k, note in enumerate(melody):
            fm = 440 * 2 ** ((note - 69) / 12) if note else 0
            fb = 440 * 2 ** ((bass[k // 4 % len(bass)] - 69) / 12)
            for i in range(n):
                t = i / self.rate
                env = min(1, i / 200) * (1 - i / n)
                v = math.sin(2 * math.pi * fb * t) * 0.22 * env
                if fm:
                    v += math.asin(math.sin(2 * math.pi * fm * t)) * 0.16 * env
                if drums and k % 4 == 2 and i < n * 0.35:
                    v += random.uniform(-0.12, 0.12) * (1 - i / (n * 0.35))
                out.append(v)
        snd = self.make(out)
        snd.set_volume(0.35)
        return snd

    def synth(self, dur, func, fade=True):
        n = int(self.rate * dur)
        edge = int(self.rate * 0.004)
        out = []
        for i in range(n):
            v = func(i / self.rate)
            if fade:  # без щелчков в начале и конце
                v *= min(1.0, i / edge, (n - i) / (edge * 4))
            out.append(v)
        return out

    def gunshot(self):
        """выстрел: резкий хлопок, низкий удар и раскат"""
        state = [0.0, 0.0]
        sin, exp, rnd = math.sin, math.exp, random.uniform

        def wave(t):
            white = rnd(-1, 1)
            state[0] += (white - state[0]) * 0.35
            state[1] += (white - state[1]) * 0.04
            crack = state[0] * 1.5 * exp(-t * 38)
            thump = sin(math.tau * (95 * t - 55 * t * t)) * 0.9 * exp(-t * 9)
            tail = state[1] * 2.6 * exp(-t * 5.5)
            return math.tanh((crack + thump + tail) * 1.5) * 0.85
        return self.make(self.synth(0.75, wave))

    def penetration(self):
        """пробитие: удар, хруст металла"""
        state = [0.0]
        sin, exp, rnd = math.sin, math.exp, random.uniform

        def wave(t):
            state[0] += (rnd(-1, 1) - state[0]) * 0.55
            crunch = state[0] * exp(-t * 16) * (1.0 if int(t * 90) % 3 else 0.35)
            thud = sin(math.tau * (140 * t - 160 * t * t)) * exp(-t * 14)
            return math.tanh((crunch * 1.6 + thud) * 1.4) * 0.75
        return self.make(self.synth(0.34, wave))

    def clang(self):
        """непробитие: глухой звон брони"""
        sin, exp, rnd = math.sin, math.exp, random.uniform

        def wave(t):
            ring = sin(math.tau * 310 * t) * exp(-t * 11) + 0.6 * sin(math.tau * 743 * t) * exp(-t * 15) \
                + 0.35 * sin(math.tau * 1190 * t) * exp(-t * 22)
            return (ring * 0.5 + rnd(-1, 1) * exp(-t * 80) * 0.6) * 0.8
        return self.make(self.synth(0.42, wave))

    def ricochet(self):
        """рикошет: щелчок и уходящий свист"""
        sin, exp, rnd = math.sin, math.exp, random.uniform

        def wave(t):
            phase = math.tau * (700 * t + 2100 / 7 * (1 - exp(-7 * t))) + sin(math.tau * 34 * t) * 1.4
            return (sin(phase) * 0.5 * exp(-t * 6) + rnd(-1, 1) * exp(-t * 90) * 0.7) * 0.7
        return self.make(self.synth(0.5, wave))

    def engine_loop(self):
        """гул дизеля: все частоты целые, поэтому петля без шва"""
        state = [0.0]
        sin, rnd = math.sin, random.uniform

        def wave(t):
            state[0] += (rnd(-1, 1) - state[0]) * 0.09
            beat = 0.6 + 0.4 * max(0.0, sin(math.tau * 17 * t)) ** 2
            body = sin(math.tau * 51 * t) + 0.55 * sin(math.tau * 102 * t) + 0.3 * sin(math.tau * 153 * t)
            return (body * 0.3 + state[0] * 1.1) * beat * 0.6
        return self.make(self.synth(1.0, wave, False))

    def tracks_loop(self):
        """гусеницы: низкий перекат с мягким перестуком траков"""
        state = [0.0, 0.0]
        sin, exp, rnd = math.sin, math.exp, random.uniform

        def wave(t):
            white = rnd(-1, 1)
            state[0] += (white - state[0]) * 0.13
            state[1] += (white - state[1]) * 0.02
            k = (t * 14) % 1 / 14
            tick = (sin(math.tau * 170 * k) * 0.45 + state[0] * 0.9) * exp(-k * 60)
            return state[1] * 2.2 * (0.7 + 0.3 * sin(math.tau * 7 * t)) + tick * 0.8
        return self.make(self.synth(1.0, wave, False))

    def lobby_music(self):
        """тема ангара в ре миноре: вступление, главная тема, подъём и повтор (16 тактов)"""
        rate, beat = self.rate, 0.56
        total = int(rate * beat * 64)
        mix = [0.0] * total
        sin, exp, cache = math.sin, math.exp, {}
        tau = math.tau

        def note(kind, midi, beats):
            key = (kind, midi, beats)
            if key in cache:
                return cache[key]
            n = int(rate * beat * beats)
            w = tau * 440 * 2 ** ((midi - 69) / 12) / rate
            if kind == "strings":  # два чуть расстроенных голоса дают объём
                out = [(sin(w * i) + sin(w * 1.006 * i) + 0.35 * sin(w * 2 * i) + 0.15 * sin(w * 3 * i)) * 0.022 *
                       min(1.0, i / (rate * 0.35), (n - i) / (rate * 0.35)) for i in range(n)]
            elif kind == "horn":
                out = [(sin(w * i) + 0.5 * sin(w * 2 * i) + 0.28 * sin(w * 3 * i) + 0.12 * sin(w * 4 * i)) * 0.085 *
                       min(1.0, i / (rate * 0.06), (n - i) / (rate * 0.14)) *
                       (1 + 0.1 * sin(tau * 5.2 * i / rate) * min(1.0, i / (rate * 0.3))) for i in range(n)]
            elif kind == "bass":
                out = [(sin(w * i) + 0.45 * sin(w * 2 * i) + 0.2 * sin(w * 3 * i)) * 0.15 * exp(-i / rate * 2.6) *
                       min(1.0, i / 90, (n - i) / 200) for i in range(n)]
            elif kind == "pluck":
                out = [(sin(w * i) + 0.4 * sin(w * 3 * i) * exp(-i / rate * 18)) * 0.06 * exp(-i / rate * 9) *
                       min(1.0, i / 40) for i in range(int(rate * 0.34))]
            elif kind == "drum":  # литавры
                out = [(sin(w * i * (1 - 0.12 * i / rate)) + 0.4 * sin(w * 1.5 * i)) * 0.24 * exp(-i / rate * 7)
                       for i in range(int(rate * 0.55))]
            else:  # малый барабан и тарелка
                size, amp, fall = {"snare": (0.18, 0.1, 22), "hat": (0.05, 0.03, 90), "crash": (1.4, 0.09, 3.2)}[kind]
                out = [random.uniform(-1, 1) * amp * exp(-i / rate * fall) for i in range(int(rate * size))]
            cache[key] = out
            return out

        def put(at, samples):
            i = int(at * beat * rate)
            end = min(total, i + len(samples))
            mix[i:end] = [a + b for a, b in zip(mix[i:end], samples)]

        dm, bb, f, c, gm, a7 = (50, 53, 57), (46, 50, 53), (53, 57, 60), (48, 52, 55), (55, 58, 62), (45, 49, 52)
        chords = [dm, dm, bb, a7, dm, bb, f, c, gm, dm, bb, a7, dm, bb, c, a7]
        theme = [[(62, 1.5), (65, .5), (69, 2)], [(70, 1), (69, 1), (65, 2)], [(69, 1.5), (72, .5), (69, 1), (65, 1)],
                 [(67, 3), (64, 1)]]
        rise = [[(70, 2), (74, 2)], [(69, 1.5), (74, .5), (77, 2)], [(77, 1), (74, 1), (70, 1), (74, 1)],
                [(73, 2), (76, 2)]]
        final = [[(74, 1.5), (72, .5), (69, 2)], [(70, 1), (72, 1), (74, 2)], [(76, 1), (72, 1), (79, 2)],
                 [(76, 1), (73, 1), (69, 2)]]
        melody = [None] * 4 + theme + rise + final
        for bar, chord in enumerate(chords):
            at = bar * 4
            for midi in chord:
                put(at, note("strings", midi + 12, 4))
            for step, midi in ((0, chord[0] - 12), (1.5, chord[0] - 12), (2, chord[2] - 12), (3, chord[0])):
                put(at + step, note("bass", midi, 1))
            arp = (chord[0], chord[1], chord[2], chord[0] + 12, chord[2], chord[1])
            for n in range(8):
                if bar < 4 or bar >= 8:
                    put(at + n * 0.5, note("pluck", arp[n % 6] + 24, 1))
            put(at, note("drum", chord[0] - 12, 1))
            if bar >= 4:
                for n in range(4):
                    put(at + n + 0.5, note("hat", 0, 0))
                    if n % 2:
                        put(at + n, note("snare", 0, 0))
                if bar % 4 == 3:
                    for n in (2.5, 2.75, 3, 3.25, 3.5, 3.75):
                        put(at + n, note("snare", 0, 0))
            if bar in (4, 8, 12):
                put(at, note("crash", 0, 0))
            when = at
            for midi, length in melody[bar] or []:
                put(when, note("horn", midi - (0 if bar < 12 else 0), length))
                if bar >= 12:
                    put(when, note("horn", midi - 12, length))
                when += length
        peak = max(1.0, max(mix), -min(mix))
        snd = self.make([v / peak for v in mix])
        snd.set_volume(0.55)
        return snd

    def build(self):
        self.sounds = {
            "shot": self.gunshot(), "pen": self.penetration(), "nopen": self.clang(), "rico": self.ricochet(),
            "boom": self.noise(1.1, 0.06, 0.9, 60),
            "fix": self.tone([440, 554, 659], 0.09, 0.3),
            "win": self.tone([392, 494, 587, 784], 0.17, 0.35),
            "lose": self.tone([392, 330, 262, 196], 0.22, 0.35),
        }
        self.loops = (self.engine_loop(), self.tracks_loop())
        self.driving = False
        self.tracks = {
            "menu": self.lobby_music(),
            "battle": self.track([50, 0, 57, 0, 55, 53, 0, 50, 48, 0, 55, 0, 53, 52, 48, 0,
                                  46, 0, 53, 0, 52, 50, 0, 46, 45, 0, 52, 0, 57, 55, 52, 49],
                                 [38, 38, 36, 36, 34, 34, 33, 33], 0.2, True),
        }
        self.tracks["battle"].set_volume(0.16)  # музыка не должна глушить бой

    def drive(self, speed):
        """speed от 0 до 1: громкость двигателя и гусениц; None выключает"""
        if not self.ok:
            return
        engine, tracks = pygame.mixer.Channel(1), pygame.mixer.Channel(2)
        if speed is None or not self.sound_on:
            if self.driving:
                engine.stop()
                tracks.stop()
                self.driving = False
            return
        if not self.driving:
            engine.play(self.loops[0], loops=-1)
            tracks.play(self.loops[1], loops=-1)
            self.driving = True
        engine.set_volume(0.2 + 0.45 * speed)
        tracks.set_volume(0.0 if speed < 0.05 else 0.12 + 0.38 * speed)

    def play(self, name, vol=1.0):
        if self.ok and self.sound_on and vol > 0.08:
            ch = self.sounds[name].play()
            if ch:
                ch.set_volume(min(1.0, vol))

    def music(self, name):
        if not self.ok:
            return
        want = name if self.music_on else None
        if want != self.current:
            self.current = want
            channel = pygame.mixer.Channel(0)
            channel.stop()
            if want:
                channel.play(self.tracks[want], loops=-1)


# ---------------------------------------------------------------- карта
SPAWN_A = [(14, 48), (18, 49), (14, 44), (22, 49), (14, 40)]
SPAWN_B = [(COLS - 1 - c, ROWS - 1 - r) for c, r in SPAWN_A]
SPAWN_FFA = [(8, 8), (44, 6), (79, 8), (8, 30), (79, 29), (8, 51), (43, 53), (79, 51)]


def tile_center(c, r):
    return (c + 0.5) * TILE, (r + 0.5) * TILE


def astar(grid, start, goal):
    sx, sy = start
    gx, gy = goal
    if start == goal or not (0 <= gx < COLS and 0 <= gy < ROWS) or grid[gy][gx] in SOLID:
        return []
    first, last = sy * COLS + sx, gy * COLS + gx
    heap, came, cost = [(0, first)], {first: None}, {first: 0}
    push, pop = heapq.heappush, heapq.heappop
    near, near_left, work = first, 10 ** 9, 0
    steps = ((1, 0, 1), (-1, 0, 1), (0, 1, 1), (0, -1, 1),
             (1, 1, 1.414), (1, -1, 1.414), (-1, 1, 1.414), (-1, -1, 1.414))
    while heap:
        cur = pop(heap)[1]
        work += 1
        left = abs(cur % COLS - gx) + abs(cur // COLS - gy)
        if left < near_left:
            near, near_left = cur, left
        if work > 1200:  # дальний путь достроится при следующем раздумье
            cur, last = near, near
        if cur == last:
            path = []
            while cur != first:
                path.append(tile_center(cur % COLS, cur // COLS))
                cur = came[cur]
            return path[::-1]
        r, c = divmod(cur, COLS)
        base = cost[cur]
        for dc, dr, w in steps:
            nc, nr = c + dc, r + dr
            if not (0 <= nc < COLS and 0 <= nr < ROWS) or grid[nr][nc] in SOLID:
                continue
            if dc and dr and (grid[r][nc] in SOLID or grid[nr][c] in SOLID):
                continue
            key, new = nr * COLS + nc, base + w
            if key not in cost or new < cost[key]:
                cost[key] = new
                came[key] = cur
                dx, dy = abs(nc - gx), abs(nr - gy)
                push(heap, (new + 1.25 * ((dx if dx > dy else dy) + 0.414 * (dy if dx > dy else dx)), key))
    return []


def reachable(grid, start):
    seen, todo = {start}, [start]
    while todo:
        c, r = todo.pop()
        for nc, nr in ((c + 1, r), (c - 1, r), (c, r + 1), (c, r - 1)):
            if (nc, nr) not in seen and grid[nr][nc] not in SOLID:
                seen.add((nc, nr))
                todo.append((nc, nr))
    return seen


def add_features(g, put, theme, density):
    """деревни, гряды скал, леса, озёра, река с бродами и дороги (всё зеркально для обеих команд)"""
    pool = list(theme.get("features", FEATURES))
    random.shuffle(pool)
    chosen = pool[:max(2, int(3 * density))]
    half = ROWS // 2
    if "river" in chosen:  # река поперёк карты, через неё несколько бродов
        phase, amp = random.uniform(2.0, 4.5), random.randint(3, 6)
        fords = [random.randrange(8, 20), random.randrange(26, 38), COLS // 2 - 2]
        for c in range(1, COLS // 2):
            r = half - 1 + int(round(amp * math.sin((c - COLS / 2) / COLS * math.tau * phase / 2)))
            ford = any(f <= c < f + 7 for f in fords)
            for dr in (0, 1):
                put(c, r + dr, ROAD if ford else WATER)
    for name in chosen:
        for _ in range({"village": 2, "ridge": 2, "forest": 2, "lake": 1, "river": 0}[name]):
            c, r = random.randrange(8, COLS - 8), random.randrange(6, half - 3)
            if name == "village":
                for bx in range(-1, 2):
                    for by in range(-1, 2):
                        if random.random() < 0.35:
                            x, y = c + bx * 5 + random.randint(0, 1), r + by * 4
                            w, h = random.randint(2, 3), 2
                            for dx in range(w):
                                for dy in range(h):
                                    put(x + dx, y + dy, HOUSE)
                            if random.random() < 0.5:
                                put(x + w, y + random.randrange(h), CRATE)
            elif name == "ridge":
                dc, dr = random.choice(((1, 0), (0, 1), (1, 1), (1, -1)))
                length = random.randint(7, 11)
                gap = random.randrange(2, length - 3)
                for i in range(length):
                    if not gap <= i < gap + 3:  # проход в гряде
                        put(c + dc * i, r + dr * i, ROCK)
                        if dc and dr:
                            put(c + dc * i + 1, r + dr * i, ROCK)
            else:
                rx, ry = random.randint(3, 7), random.randint(2, 5)
                if name == "lake":
                    rx, ry = max(2, rx - 2), max(2, ry - 1)
                water = ICE if any(k == ICE for k, _, _ in theme["gen"]) else WATER
                for dx in range(-rx, rx + 1):
                    for dy in range(-ry, ry + 1):
                        far = (dx / rx) ** 2 + (dy / ry) ** 2 + random.uniform(-0.15, 0.15)
                        if far <= 1:
                            if name == "lake":
                                put(c + dx, r + dy, water)
                            elif random.random() < 0.7:
                                put(c + dx, r + dy, BUSH)
    # две извилистые дороги: идут по земле, речку пересекают только по бродам
    for _ in range(2):
        r = random.randrange(8, half - 4)
        for c in range(1, COLS - 1):
            if random.random() < 0.22:
                r = max(3, min(half - 2, r + random.choice((-1, 1))))
            for dr in (0, 1):
                if g[r + dr][c] in (EMPTY, BUSH):
                    put(c, r + dr, ROAD)


def make_map(theme, density=1.0):
    spawns = SPAWN_A + SPAWN_B + SPAWN_FFA
    while True:
        g = [[EMPTY] * COLS for _ in range(ROWS)]

        def put(c, r, t):
            if 0 < c < COLS - 1 and 0 < r < ROWS - 1:
                g[r][c] = t
                g[ROWS - 1 - r][COLS - 1 - c] = t

        for kind, count, size in theme["gen"]:
            many = 3.5 if kind == BUSH else 2  # кустов больше: они прячут, но не загораживают проезд
            for _ in range(int(count * density * many)):
                c, r = random.randrange(2, COLS - 2), random.randrange(2, ROWS // 2 + 1)
                for _ in range(random.randint(2, size)):
                    put(c, r, kind)
                    if random.random() < 0.5:
                        c += random.choice((-1, 1))
                    else:
                        r += random.choice((-1, 1))
        add_features(g, put, theme, density)
        for c, r in spawns:
            for dc in (-1, 0, 1):
                for dr in (-1, 0, 1):
                    put(c + dc, r + dr, EMPTY)
        for c in range(COLS // 2 - 3, COLS // 2 + 3):
            for r in range(ROWS // 2 - 3, ROWS // 2 + 3):
                if g[r][c] != BUSH:
                    put(c, r, EMPTY)
        for c in range(COLS):
            g[0][c] = g[ROWS - 1][c] = ROCK
        for r in range(ROWS):
            g[r][0] = g[r][COLS - 1] = ROCK
        put(COLS // 2, ROWS // 2, EMPTY)
        open_cells = reachable(g, (COLS // 2, ROWS // 2))
        if all(s in open_cells for s in spawns):
            # замкнутые карманы засыпаются камнем, чтобы боты не искали туда путь
            for r in range(1, ROWS - 1):
                for c in range(1, COLS - 1):
                    if g[r][c] not in SOLID and (c, r) not in open_cells:
                        g[r][c] = ROCK
            return g


def draw_tile(surf, grid, c, r, theme, left=0, top=0):
    x, y = c * TILE - left, r * TILE - top
    t = grid[r][c]
    rnd = random.Random(c * 977 + r)
    base = theme["ground"] if (c + r) % 2 else shade(theme["ground"], 0.97)
    surf.fill(base, (x, y, TILE, TILE))
    for _ in range(9):
        k = rnd.uniform(0.89, 1.11)
        pygame.draw.circle(surf, shade(base, k), (x + rnd.randint(4, 55), y + rnd.randint(4, 55)), rnd.randint(2, 4))
    if t == ROCK:
        pygame.draw.rect(surf, shade(theme["rock"], 0.6), (x, y + 4, TILE, TILE - 4), border_radius=14)
        pygame.draw.rect(surf, theme["rock"], (x + 3, y + 2, TILE - 7, TILE - 12), border_radius=14)
        pygame.draw.line(surf, shade(theme["rock"], 0.8), (x + 12, y + rnd.randint(14, 40)),
                         (x + 42, y + rnd.randint(14, 40)), 3)
    elif t == HOUSE:
        roof = ((156, 82, 62), (98, 104, 122), (130, 100, 66))[((c // 5) + (r // 4)) % 3]
        surf.fill(shade(roof, 0.55), (x, y, TILE, TILE))
        # край крыши только там, где дом кончается
        left = 0 if grid[r][c - 1] == HOUSE else 5
        right = 0 if grid[r][c + 1] == HOUSE else 5
        top = 0 if grid[r - 1][c] == HOUSE else 5
        bottom = 0 if grid[r + 1][c] == HOUSE else 9
        surf.fill(roof, (x + left, y + top, TILE - left - right, TILE - top - bottom))
        for line in range(12, TILE - 8, 12):
            pygame.draw.line(surf, shade(roof, 0.82), (x + left, y + line), (x + TILE - right - 1, y + line), 2)
        if not top and bottom:
            pygame.draw.line(surf, shade(roof, 1.3), (x + left, y + 2), (x + TILE - right - 1, y + 2), 4)
        if (c + r) % 3 == 0:
            surf.fill((66, 56, 52), (x + 22, y + 14, 12, 14))  # труба
    elif t == ROAD:
        dirt = shade(theme["ground"], 0.78)
        surf.fill(dirt, (x, y, TILE, TILE))
        for _ in range(7):
            pygame.draw.circle(surf, shade(dirt, rnd.uniform(0.85, 1.18)),
                               (x + rnd.randint(4, 55), y + rnd.randint(4, 55)), rnd.randint(2, 3))
    elif t == CRATE:
        pygame.draw.rect(surf, (96, 66, 38), (x + 3, y + 3, TILE - 6, TILE - 6))
        pygame.draw.rect(surf, (164, 120, 70), (x + 7, y + 7, TILE - 14, TILE - 14))
        pygame.draw.line(surf, (96, 66, 38), (x + 8, y + 8), (x + 51, y + 51), 6)
        pygame.draw.line(surf, (96, 66, 38), (x + 51, y + 8), (x + 8, y + 51), 6)
    elif t in (WATER, ICE):
        col = (66, 112, 142) if t == WATER else (166, 206, 228)
        surf.fill(col, (x, y, TILE, TILE))
        for _ in range(3):
            px, py = x + rnd.randint(5, 35), y + rnd.randint(8, 50)
            pygame.draw.line(surf, shade(col, 1.3), (px, py), (px + 18, py - (6 if t == ICE else 0)), 2)


def make_bush(theme):
    key = (255, 0, 255)
    s = pygame.Surface((TILE + 16, TILE + 16)).convert()
    s.fill(key)
    rnd = random.Random(5)
    for _ in range(26):
        pygame.draw.circle(s, rnd.choice(theme["leaf"]), (rnd.randint(16, 60), rnd.randint(16, 60)), rnd.randint(9, 15))
    s.set_colorkey(key, pygame.RLEACCEL)
    return s


def draw_symbol(surf, nation, x, y, r):
    """собственный знак отметки для каждой нации"""
    circle, poly = pygame.draw.circle, pygame.draw.polygon
    star = [(x + math.cos(-math.pi / 2 + i * math.pi / 5) * (r if i % 2 == 0 else r * 0.45),
             y + math.sin(-math.pi / 2 + i * math.pi / 5) * (r if i % 2 == 0 else r * 0.45)) for i in range(10)]
    if nation == 0:
        poly(surf, (230, 50, 40), star)
    elif nation == 1:
        poly(surf, (240, 240, 240), [(x, y - r), (x + r, y), (x, y + r), (x - r, y)])
        circle(surf, (30, 30, 30), (x, y), max(1, r // 3))
    elif nation == 2:
        poly(surf, (245, 245, 245), star)
    elif nation == 3:
        for k, col in ((1.0, (40, 60, 160)), (0.66, (240, 240, 240)), (0.34, (200, 40, 40))):
            circle(surf, col, (x, y), max(1, int(r * k)))
    elif nation == 4:
        for i, col in enumerate(((40, 70, 180), (240, 240, 240), (210, 40, 40))):
            surf.fill(col, (x - r + i * r * 2 // 3, y - r, r * 2 // 3 + 1, r * 2))
    elif nation == 5:
        circle(surf, (240, 240, 240), (x, y), r)
        circle(surf, (200, 30, 40), (x, y), max(1, int(r * 0.65)))
    elif nation == 6:
        poly(surf, (250, 205, 40), [(x, y - r), (x + r, y + r), (x - r, y + r)])
    else:
        circle(surf, (50, 90, 190), (x, y), r)
        circle(surf, (250, 210, 60), (x, y), max(1, r // 2))


# ---------------------------------------------------------------- облик настоящих машин
# башня, смещение, размер башни, длина и толщина ствола, дульный тормоз, длина и ширина корпуса, нос, приметы
LOOK_KEYS = ("turret", "pos", "rad", "barrel", "bw", "muzzle", "length", "width", "nose", "extra")


def _look(turret, pos, rad, barrel, bw, muzzle, length, width, nose, extra=""):
    return dict(zip(LOOK_KEYS, (turret, pos, rad, barrel, bw, muzzle, length, width, nose, extra.split())))


# строка: облик, затем все машины, которые так выглядят; третье — оценка красоты от 1 (F) до 9 (S+++)
LOOK_TABLE = (
    # СССР
    (_look("tiny", .05, .36, 1.25, .16, 0, 1.9, 1.45, "flat", "tail"), "МС-1", 3),
    (_look("cone", .05, .42, 1.55, .17, 0, 2.2, 1.5, "wedge", "fenders"), "БТ-7|А-20", 6),
    (_look("round", -.1, .42, 1.5, .17, 0, 2.15, 1.55, "flat", "fenders"), "Т-26|T-26 (кит.)|T-26G|Vickers Mk.E", 4),
    (_look("round", .1, .46, 1.65, .18, 0, 2.15, 1.6, "slope", "fenders"), "Т-46|Т-50|МТ-25", 4),
    (_look("dome", -.05, .5, 1.7, .2, 1, 2.25, 1.65, "slope", "cyl"), "ЛТТБ", 5),
    (_look("dome", .02, .52, 2.0, .19, 2, 2.5, 1.65, "boat", "fume"), "ПТ-76|Type 62|WZ-131G|WZ-132|WZ-132A|WZ-132-1|WZ-132-1 GF|59-16|WZ-131 Z", 5),
    (_look("flat", .05, .66, 2.25, .2, 1, 2.3, 1.75, "slope", "cyl fume"), "Т-54 обл.|Т-100 ЛТ", 7),
    (_look("tiger", .12, .5, 1.3, .24, 0, 2.3, 1.7, "flat", "twins fenders"), "Т-28|Т-35", 7),
    (_look("hex", .2, .6, 1.8, .2, 0, 2.4, 1.85, "slope", "cyl wide"), "Т-34|Type T-34", 8),
    (_look("t34", .18, .68, 2.15, .23, 0, 2.4, 1.85, "slope", "cyl wide mg"), "Т-34-85|Т-34-88|Т-43|T-34-1|T-34-2|Type 58", 9),
    (_look("t34", .08, .7, 2.35, .24, 1, 2.5, 1.85, "slope", "cyl fenders"), "Т-44|Т-44-100|T-34-3", 7),
    (_look("flat", .15, .76, 2.45, .25, 1, 2.45, 1.9, "slope", "cyl fenders"), "Т-54 обр.1|Т-54|Type 59|WZ-120|T-34-2G", 8),
    (_look("flat", .1, .8, 2.65, .26, 0, 2.55, 1.9, "slope", "cyl fenders fume"), "Т-62А|121|121B|Объект 907", 9),
    (_look("box", .05, .6, 1.5, .34, 2, 2.3, 1.75, "flat", "fenders"), "КВ-2", 7),
    (_look("hex", .08, .6, 1.95, .24, 0, 2.55, 1.75, "flat", "fenders tools"), "КВ-1|КВ-1С|КВ-85|КВ-1 (кит.)|T1 Heavy", 6),
    (_look("t34", .14, .66, 2.3, .26, 2, 2.55, 1.8, "slope", "fenders cyl"), "ИС|IS-2 (кит.)|110", 7),
    (_look("pan", .12, .8, 2.45, .28, 2, 2.6, 1.95, "pike", "cyl mg"), "ИС-3|ИС-5|WZ-111|112|ИС-3-II|WZ-110 II", 9),
    (_look("pan", .05, .74, 2.6, .27, 2, 2.7, 1.9, "pike", "fenders cyl"), "Т-10|113|ИС-4-II|WZ-111 II|WZ-114 II|WZ-5A II", 7),
    (_look("pan", -.05, .82, 2.9, .3, 2, 2.85, 1.95, "pike", "fenders mg fume"), "ИС-7", 9),
    (_look("round", -.15, .74, 2.6, .28, 1, 2.75, 1.95, "pike", "skirts cyl"), "Объект 260", 9),
    (_look("t34", .05, .7, 2.3, .28, 2, 2.6, 1.85, "slope", "fenders"), "ИС-2-II|ИС-6-II|СТ-II|КВ-4-II", 6),
    # СССР: самоходки
    (_look("cab_mid", 0, .5, 1.9, .2, 0, 2.2, 1.6, "slope", "open"), "СУ-76|SU-76 (кит.)", 4),
    (_look("cab_front", 0, .6, 2.1, .26, 0, 2.4, 1.85, "slope", "cyl"), "СУ-85Б|СУ-85|СУ-100|60G FT|T-26G FT|M3G FT", 7),
    (_look("cab_front", 0, .7, 1.8, .36, 2, 2.6, 1.85, "flat", "fenders"), "СУ-152|ИСУ-152", 8),
    (_look("cab_rear", 0, .7, 2.6, .28, 1, 2.6, 1.9, "slope", "cyl fume"), "Объект 704|WZ-111-1G|WZ-113G", 8),
    (_look("cab_mid", 0, .72, 2.7, .32, 1, 2.7, 1.95, "pike", "skirts fume"), "Объект 268", 9),
    (_look("open", 0, .5, 1.7, .26, 2, 2.3, 1.65, "slope", "shells"), "SU-26|SU-8", 3),
    (_look("open", 0, .6, 2.1, .4, 0, 2.6, 1.75, "flat", "shells spade"), "S-51|SU-14-1|SU-14-2|Obj. 212", 4),
    (_look("open", 0, .6, 2.45, .34, 2, 2.6, 1.85, "pike", "shells spade"), "Obj. 261", 6),
    # Германия
    (_look("tiny", -.05, .4, 1.2, .14, 0, 2.0, 1.45, "flat", "twin_gun fenders"), "Pz. I", 4),
    (_look("hex", -.05, .46, 1.45, .14, 0, 2.15, 1.55, "step", "fenders tools"), "Pz. II|Pz. II Luchs|Pz. 35 (t)|Pz. 38(t)|LT vz. 35|LT vz. 38", 5),
    (_look("hex", .05, .52, 1.8, .18, 1, 2.3, 1.65, "step", "fenders skirts"), "VK 16.02|VK 28.01|Aufkl. Panther|HWK 30", 6),
    (_look("wedge", -.1, .56, 2.4, .2, 1, 2.5, 1.7, "slope", "fume fenders"), "Ru 251|SPz 57", 8),
    (_look("tiger", 0, .56, 1.5, .2, 0, 2.3, 1.65, "step", "fenders tools"), "Pz. III", 6),
    (_look("tiger", -.02, .58, 2.05, .2, 1, 2.35, 1.7, "step", "schurzen mg"), "Pz. IV|Pz. IV H|Pz. V/IV", 7),
    (_look("panther", -.05, .66, 2.55, .2, 1, 2.6, 1.9, "slope", "schurzen spare"), "VK 30.02|Panther|Panther II", 9),
    (_look("panther", -.05, .72, 2.65, .24, 2, 2.7, 1.95, "slope", "skirts fume"), "E 50|E 50 M", 8),
    (_look("wedge", .02, .7, 2.75, .22, 1, 2.65, 1.85, "slope", "skirts fume tools"), "Leopard 1", 9),
    (_look("tiger", .05, .72, 2.2, .26, 2, 2.6, 2.0, "flat", "twins wide tools spare"), "Tiger I|VK 36.01 H|VK 30.01 H", 9),
    (_look("tiger", .1, .66, 2.0, .24, 1, 2.5, 1.9, "flat", "fenders"), "Nb.Fz.", 2),
    (_look("king", -.1, .76, 2.75, .26, 2, 2.8, 2.0, "slope", "schurzen spare mg"), "Tiger II|VK 45.02|E 75|Löwe|VK 72.01 K|Tiger II Zw|E 75 Zw|VK 45.02 Zw", 9),
    (_look("mouse", -.28, .84, 2.6, .34, 0, 3.0, 2.15, "flat", "skirts wide twin_side"), "Maus", 8),
    (_look("king", -.22, .9, 2.75, .34, 2, 2.95, 2.15, "slope", "skirts wide"), "E 100 Zw|VK 90.01 Zw", 8),
    (_look("cab_mid", 0, .5, 1.9, .2, 2, 2.2, 1.55, "slope", "open"), "Marder II|Wespe|Pz.Sfl. IVb", 4),
    (_look("cab_mid", 0, .58, 1.9, .24, 2, 2.3, 1.75, "slope", "schurzen"), "Hetzer|Dicker Max|E 25", 7),
    (_look("cab_front", 0, .6, 2.1, .24, 1, 2.45, 1.8, "step", "schurzen spare"), "StuG III|Jagdpanzer IV", 8),
    (_look("cab_mid", 0, .72, 2.75, .28, 2, 2.75, 1.95, "slope", "schurzen spare"), "Jagdpanther", 9),
    (_look("cab_rear", 0, .72, 2.8, .28, 1, 2.8, 1.9, "flat", "fenders"), "Ferdinand", 6),
    (_look("cab_mid", 0, .8, 2.9, .32, 0, 2.9, 2.1, "slope", "skirts wide"), "Jagdtiger|JPz E 100", 8),
    (_look("open", 0, .56, 1.6, .42, 0, 2.4, 1.7, "slope", "shells"), "Grille|Hummel", 5),
    (_look("open", 0, .66, 2.2, .44, 2, 2.8, 2.0, "slope", "shells spare"), "G.W. Panther|G.W. Tiger|G.W. E 100", 6),
    (_look("open", 0, .55, 1.5, .38, 0, 2.4, 1.75, "boat", "shells"), "G.W. Mk. VI (e)", 3),
    # США
    (_look("round", .05, .4, 1.3, .15, 0, 2.0, 1.5, "step", "tail fenders"), "M1 Combat|M2A4|M2 Medium", 3),
    (_look("hex", .05, .48, 1.55, .18, 0, 2.2, 1.65, "slope", "fenders tools"), "M3 Stuart|M5 Stuart|M3 (кит.)|M5A1 (кит.)", 5),
    (_look("sherman", .1, .56, 1.8, .2, 1, 2.3, 1.7, "slope", "fenders mg"), "M24 Chaffee|M24 (кит.)|T21|T37", 6),
    (_look("sherman", .05, .58, 2.25, .2, 2, 2.4, 1.75, "slope", "fume mg"), "M41 Bulldog|M41 (яп.)|Type 64|Type 64 LT", 7),
    (_look("box", .05, .66, 1.55, .38, 2, 2.35, 1.75, "slope", "mg"), "T49", 6),
    (_look("wedge", .05, .6, 1.3, .36, 0, 2.3, 1.7, "boat", "mg fume"), "XM551", 6),
    (_look("round", .1, .5, 1.4, .24, 0, 2.2, 1.7, "step", "side_gun"), "M3 Lee", 3),
    (_look("sherman", .08, .66, 2.0, .22, 0, 2.35, 1.75, "round", "fenders tools mg"), "M4 Sherman|M4A3E8|M4 (кит.)|T14", 8),
    (_look("sherman", .02, .72, 2.4, .25, 2, 2.55, 1.9, "slope", "fenders mg tools"), "T20|M26 Pershing|T26E4|T23E3", 8),
    (_look("sherman", .02, .76, 2.55, .25, 1, 2.65, 1.9, "round", "fenders mg fume"), "M46 Patton|M48 Patton|M60|59-Patton", 8),
    (_look("box", .12, .62, 2.0, .26, 0, 2.7, 1.8, "slope", "fenders mg"), "M6|M6A2E1|M6A2 Twin", 5),
    (_look("king", -.05, .74, 2.8, .3, 2, 2.75, 1.95, "round", "mg fenders"), "T29|T32|T34|T29 Twin|T32 Twin", 7),
    (_look("sherman", -.02, .8, 2.7, .28, 1, 2.8, 1.95, "boat", "mg fume fenders"), "M103|T110E5|T110 Twin|M-VI-Y", 8),
    (_look("osc", 0, .72, 2.6, .28, 1, 2.65, 1.9, "boat", "mg fume"), "T54E1|T57 Heavy|T57 Twin", 8),
    (_look("cab_mid", 0, .5, 1.5, .22, 0, 2.2, 1.6, "step", "open"), "T18|M8A1", 3),
    (_look("open_turret", -.05, .62, 2.2, .22, 0, 2.4, 1.75, "slope", "fenders"), "M10 Wolverine|M36 Jackson", 6),
    (_look("cab_rear", 0, .6, 2.6, .26, 1, 2.6, 1.8, "slope", "fenders mg"), "T25 AT", 5),
    (_look("cab_front", 0, .82, 2.8, .32, 0, 2.8, 2.2, "flat", "twins wide"), "T28|T95", 5),
    (_look("cab_rear", 0, .78, 2.8, .34, 1, 2.75, 1.95, "boat", "fume mg"), "T110E4", 7),
    (_look("open", 0, .48, 1.4, .26, 0, 2.25, 1.65, "step", "shells"), "M7 Priest|M37|M7G", 3),
    (_look("open", 0, .55, 1.9, .34, 0, 2.4, 1.75, "slope", "shells spade"), "M41 HMC|M44|M12|M40", 4),
    (_look("open", 0, .7, 2.3, .46, 0, 2.75, 1.95, "slope", "shells spade"), "T92|M53/M55", 6),
    # Британия
    (_look("round", .0, .38, 1.3, .14, 0, 2.0, 1.45, "flat", "fenders"), "Vickers Mk.I|Vickers Mk.II|Medium Mk.III|Vickers Mk.VI", 2),
    (_look("hex", .0, .46, 1.55, .16, 0, 2.2, 1.55, "step", "fenders tools"), "Tetrarch|Harry Hopkins|GSR 3301|Cruiser III", 4),
    (_look("wedge", -.05, .55, 1.9, .19, 1, 2.35, 1.65, "boat", "fenders fume"), "LHMTV|Setter|Scorpion|Manticore", 7),
    (_look("hex", 0, .56, 1.6, .19, 0, 2.35, 1.7, "flat", "fenders"), "Crusader", 7),
    (_look("box", .05, .62, 1.9, .2, 0, 2.4, 1.8, "flat", "fenders tools mg"), "Cromwell", 7),
    (_look("box", .05, .66, 2.2, .22, 0, 2.45, 1.8, "flat", "schurzen tools"), "Comet", 8),
    (_look("king", .02, .68, 2.45, .22, 0, 2.6, 1.85, "slope", "skirts basket"), "Centurion I|Centurion 3|Centurion 5/1|Strv 81", 8),
    (_look("king", .02, .72, 2.7, .25, 0, 2.65, 1.9, "slope", "skirts basket fume"), "Centurion 7/1|Caernarvon|Caernarvon AX|Caernarvon Twin", 8),
    (_look("wedge", .02, .78, 2.8, .26, 0, 2.75, 1.95, "boat", "skirts basket fume"), "Chieftain|Chieftain T95", 9),
    (_look("king", .05, .76, 2.75, .28, 0, 2.7, 1.95, "slope", "skirts basket fume"), "Conqueror|FV215b|Conqueror Twin|FV215 Twin", 8),
    (_look("box", .1, .5, 1.4, .18, 0, 2.6, 1.75, "flat", "all_round"), "Matilda|Valentine AT|Excelsior", 5),
    (_look("box", .12, .54, 1.7, .2, 0, 2.8, 1.75, "flat", "all_round fenders"), "Churchill I|Churchill VII|Black Prince", 6),
    (_look("round", .05, .6, 1.9, .2, 0, 3.15, 1.65, "flat", "all_round"), "TOG II|TOG Twin", 2),
    (_look("cab_rear", 0, .52, 2.3, .2, 0, 2.35, 1.65, "boat", "open"), "Alecto|Archer", 3),
    (_look("open_turret", -.02, .66, 2.5, .22, 2, 2.45, 1.75, "slope", "fenders"), "Achilles|Challenger|Charioteer", 5),
    (_look("cab_front", 0, .82, 2.75, .28, 2, 2.9, 2.15, "flat", "wide twins"), "Tortoise|AT 15A", 4),
    (_look("box", -.2, 1.0, 2.2, .5, 2, 2.5, 1.8, "slope", "basket"), "FV4005", 2),
    (_look("cab_rear", 0, .76, 2.8, .36, 1, 2.75, 1.95, "slope", "skirts fume"), "FV217 Badger", 7),
    (_look("cab_rear", 0, .5, 1.3, .3, 0, 2.2, 1.6, "flat", "open"), "Birch Gun|Bishop", 1),
    (_look("open", 0, .5, 1.6, .28, 2, 2.3, 1.65, "step", "shells"), "Sexton II|Crusader 5.5", 3),
    (_look("open", 0, .6, 1.8, .46, 0, 2.6, 1.9, "boat", "shells spade"), "FV304|FV207|Conqueror GC", 4),
    # Франция
    (_look("tiny", .05, .36, 1.2, .15, 0, 1.9, 1.4, "round", "tail"), "Renault FT|Renault Otsu", 4),
    (_look("round", .0, .42, 1.3, .16, 0, 2.05, 1.55, "round", "tail fenders"), "D1|D2|Hotchkiss H35|AMR 35|AMX 38", 3),
    (_look("round", .15, .48, 1.4, .18, 0, 2.4, 1.7, "step", "side_gun tail"), "B1|B1 bis", 4),
    (_look("round", .08, .52, 1.8, .2, 0, 2.3, 1.7, "round", "fenders"), "SOMUA S35|SARL 42|BDR G1B|ELC Even 30", 5),
    (_look("osc", -.15, .6, 2.3, .2, 1, 2.3, 1.65, "slope", "fenders"), "AMX 12 49|AMX 12 t|AMX 13 57|AMX 13 57 GF|AMX 13 75|AMX 13 90|AMX 13 105|ELC bis", 8),
    (_look("osc", -.1, .72, 2.6, .24, 1, 2.6, 1.85, "slope", "fenders basket"), "Lorraine 40 t|AMX CDC|B-C 25 t", 8),
    (_look("wedge", -.02, .68, 2.7, .22, 2, 2.6, 1.8, "boat", "fume basket"), "AMX 30 proto|AMX 30 B", 8),
    (_look("t34", .08, .66, 2.3, .24, 2, 2.75, 1.8, "slope", "fenders"), "ARL 44|FCM 50 t|AMX M4 45|ARL 44 Duo|AMX M4 Duo", 6),
    (_look("osc", -.08, .8, 2.75, .28, 2, 2.75, 1.95, "pike", "fenders basket"), "AMX 50 100|AMX 50 120|AMX 50 B|AMX M4 49|AMX M4 54|AMX 65 Duo|AMX 50 B Duo", 9),
    (_look("cab_mid", 0, .56, 2.1, .22, 0, 2.3, 1.65, "slope", "tail"), "Somua SAu 40|S35 CA|ARL V39", 4),
    (_look("cab_rear", 0, .68, 2.7, .26, 1, 2.6, 1.85, "boat", "fume"), "AMX AC 46|AMX AC 48", 6),
    (_look("cab_mid", 0, .78, 2.9, .34, 1, 2.8, 2.0, "pike", "fume fenders"), "AMX 50 Foch|AMX Foch|Foch 155", 8),
    (_look("open", 0, .46, 1.4, .26, 0, 2.2, 1.55, "flat", "shells tail"), "Lorraine 39L|AMX 105 AM|AMX 13 105 AM", 4),
    (_look("open", 0, .56, 2.4, .36, 2, 2.4, 1.7, "slope", "shells spade"), "AMX 13 F3|Lorr. 155 50|Lorr. 155 51", 6),
    (_look("turret_arty", -.25, .86, 2.4, .38, 2, 2.7, 1.9, "slope", "basket"), "BC 155 58", 7),
    # Япония
    (_look("tiny", .1, .4, 1.3, .15, 0, 2.05, 1.45, "step", "tail"), "Type 89|Type 94|Ha-Go|Ke-Ni|Ke-To|Ke-Ho", 3),
    (_look("round", .05, .52, 1.65, .18, 0, 2.3, 1.6, "step", "fenders tail"), "Chi-He|Chi-Nu|Chi-Nu Kai|Type 91|Type 95|Type 2597", 4),
    (_look("hex", .0, .6, 2.1, .22, 1, 2.45, 1.75, "slope", "fenders"), "Chi-To|Chi-Ri|Heavy No.VI", 6),
    (_look("sherman", 0, .66, 2.35, .22, 1, 2.5, 1.8, "boat", "mg fume fenders"), "STA-1|STA-2|STA-2 kai|Type 61|Type 61 B", 7),
    (_look("flat", .05, .74, 2.65, .24, 1, 2.6, 1.85, "slope", "skirts fume basket"), "STB-1|STB-1 Kai", 9),
    (_look("tiger", .2, .7, 1.8, .28, 0, 2.9, 2.0, "flat", "twins wide"), "O-I Exp.|O-I|O-Ni|Type 91 Twin|Type 95 Twin|O-I Twin|Type 2605 Twin", 4),
    (_look("box", -.05, .72, 2.1, .3, 0, 2.75, 2.0, "flat", "skirts"), "O-Ho|Type 4|Type 5|Type 71", 6),
    (_look("cab_mid", 0, .5, 1.8, .2, 0, 2.1, 1.55, "step", "open"), "Ho-Ni I|Ho-Ni III|Type 3 Ho-Ni|Ho-Ro|Na-To", 3),
    (_look("cab_rear", 0, .76, 2.8, .3, 1, 2.7, 1.95, "slope", "fume fenders"), "Ho-Ri I|Ho-Ri III", 7),
    (_look("cab_front", 0, .48, 1.9, .2, 0, 2.0, 1.55, "slope", "twin_gun"), "Type 60 SPRG", 4),
    (_look("open", 0, .45, 1.3, .26, 0, 2.1, 1.55, "step", "shells tail"), "Ho-To|Ha-To|Ji-Ro", 2),
    (_look("turret_arty", -.22, .82, 2.2, .3, 2, 2.6, 1.85, "slope", "mg fume"), "Type 74 SPH|Type 75 SPH|Type 99 SPH|Type 54|Type 70|Type 83", 6),
    # Китай и остальные
    (_look("round", .0, .4, 1.3, .15, 0, 2.1, 1.5, "round", "fenders"), "NC-31", 3),
    (_look("turret_arty", -.24, .84, 2.6, .28, 2, 2.75, 1.85, "slope", "fume mg"), "PLZ-89|PLZ-45|PLZ-05|Palmaria", 7),
    (_look("round", .05, .44, 1.45, .16, 0, 2.1, 1.55, "flat", "fenders"), "Strv fm/21|Strv m/38|Strv m/40|AH-IV|4TP|10TP|13TP", 3),
    (_look("tiny", .1, .34, 1.1, .14, 0, 1.75, 1.3, "slope", "twin_gun"), "CV 33", 2),
    (_look("hex", .05, .58, 1.9, .2, 0, 2.4, 1.7, "step", "fenders"), "Strv m/42|Strv 74|Lago|P.43|P.43 bis|Sav m/43|Strv 74A2", 5),
    (_look("t34", .05, .66, 2.3, .22, 1, 2.4, 1.8, "slope", "fenders fume"), "CS-52 LIS|25TP|40TP|45TP|Emil 1951|P.44 Pantera", 6),
    (_look("wedge", -.05, .66, 2.65, .22, 1, 2.55, 1.75, "boat", "fume skirts"), "CS-59|CS-63|Standard B|Progetto 65|UDES 15/16", 8),
    (_look("pan", .05, .78, 2.65, .28, 2, 2.7, 1.95, "pike", "cyl skirts"), "50TP|53TP|60TP", 8),
    (_look("osc", -.12, .7, 2.6, .24, 1, 2.65, 1.85, "slope", "fenders basket"), "Strv 74 Duo|Strv 42 Duo|Emil Duo|Kranvagn Duo", 7),
    (_look("cab_mid", 0, .56, 2.0, .24, 0, 2.3, 1.7, "slope", "open"), "Sav m/40|Pvlv fm/43|Semovente 105", 4),
    (_look("open_turret", -.05, .56, 2.2, .24, 1, 2.35, 1.7, "slope", "fume"), "Ikv 72|Ikv 65|Ikv 103|Ikv 102", 4),
    (_look("wedge_fixed", 0, .72, 2.9, .24, 0, 2.7, 1.9, "wedge", "skirts twins"), "UDES 03|Strv S1|Strv 103B", 9),
    (_look("cab_rear", 0, .72, 3.0, .3, 2, 2.85, 1.85, "boat", "fume"), "Minotauro", 7),
    (_look("open", 0, .62, 2.3, .44, 2, 2.7, 1.9, "slope", "shells spade"), "Semovente 149", 4),
    (_look("turret_arty", -.2, .98, 2.5, .36, 2, 2.9, 2.0, "boat", "basket skirts"), "Bandkanon|Bkan 1C|FH77 Archer", 6),
    # колёсные
    (_look("round", .05, .42, 1.3, .14, 0, 2.2, 1.4, "boat", "w3"), "BA-11M|M8 Greyhound|T18E2 Boarhound|Sd.Kfz. 234", 5),
    (_look("tiny", .2, .38, 1.2, .14, 0, 2.6, 1.5, "boat", "w4 hatches"), "BTR-152K|BTR-60P|BTR-80A|V-150 Commando", 3),
    (_look("hex", -.02, .52, 1.9, .2, 1, 2.5, 1.5, "boat", "w4"), "Luchs 8x8|Type 87 RCV|Hotchkiss EBR|Panhard EBR 75", 6),
    (_look("osc", -.02, .58, 2.3, .22, 1, 2.55, 1.55, "boat", "w4"), "Panhard EBR 90|Panhard EBR 105|EBR 75 Mle 54|Panhard AML Lynx", 8),
    (_look("wedge", -.1, .66, 2.7, .24, 2, 2.7, 1.65, "boat", "w4 fume"), "Radpanzer 90|RKPz 90|Type 16|M1128|Type 19", 8),
)
LOOKS, BEAUTY = {}, {}
for _shape, _names, _score in LOOK_TABLE:
    for _name in _names.split("|"):
        LOOKS[_name], BEAUTY[_name] = _shape, _score


def smooth_zoom(img, zoom):
    return pygame.transform.smoothscale(img, (max(1, int(img.get_width() * zoom)), max(1, int(img.get_height() * zoom))))


class BigPen:
    """рисует в увеличенном в k раз виде; после уменьшения линии получаются ровными и сглаженными"""

    def __init__(self, k):
        self.k = k

    def _pt(self, p):
        return (p[0] * self.k, p[1] * self.k)

    def _rect(self, r):
        return pygame.Rect([int(v * self.k) for v in r])

    def polygon(self, surf, color, pts, width=0):
        pygame.draw.polygon(surf, color, [self._pt(p) for p in pts], width * self.k)

    def circle(self, surf, color, pos, rad, width=0):
        pygame.draw.circle(surf, color, self._pt(pos), rad * self.k, width * self.k)

    def rect(self, surf, color, r, width=0, border_radius=0):
        pygame.draw.rect(surf, color, self._rect(r), width * self.k, border_radius=border_radius * self.k)

    def ellipse(self, surf, color, r, width=0):
        pygame.draw.ellipse(surf, color, self._rect(r), width * self.k)

    def line(self, surf, color, a, b, width=1):
        pygame.draw.line(surf, color, self._pt(a), self._pt(b), width * self.k)

    def lines(self, surf, color, closed, pts, width=1):
        pts = [self._pt(p) for p in pts]
        pygame.draw.lines(surf, color, closed, pts, width * self.k)
        for p in pts:  # без щербин на изломах
            pygame.draw.circle(surf, color, p, width * self.k // 2)


def make_sprites(spec, color, marks=0, scale=1):
    """вид сверху по приметам настоящей машины: корпус и отдельно то, что поворачивается с орудием"""
    rng = random.Random(zlib.crc32(("%s %s" % (spec["id"], spec["name"])).encode("utf-8")))
    camo = color[3] if len(color) > 3 else 0
    color = tuple(color[:3])
    tone = rng.uniform(0.94, 1.08)
    light, dark, deep = shade(color, tone), shade(color, 0.68 * tone), shade(color, 0.5)
    ink, black, steel = (30, 30, 28), (42, 42, 40), (84, 84, 78)
    r, nation, kind = spec["r"], spec["nation"], spec["kind"]
    look = LOOKS.get(spec["name"]) or LOOKS["ИС" if kind == "h" else "Т-34"]
    fine = 2 if scale > 1 else 3  # во сколько раз крупнее рисуется перед уменьшением
    k = scale * fine
    d, extra = BigPen(k), look["extra"]
    size = int(r * 6.0)
    cx = cy = size // 2
    hull, tur = pygame.Surface((size * k, size * k), pygame.SRCALPHA), pygame.Surface((size * k, size * k), pygame.SRCALPHA)
    u = lambda v: int(round(v * r))
    length, width = u(look["length"]), u(look["width"])
    front, back = cx + length // 2 + 2, cx - length // 2

    def poly(surf, fill, pts, line=2):
        d.polygon(surf, fill, pts)
        d.polygon(surf, ink, pts, line)

    def disc(surf, fill, pos, rad, line=2):
        d.circle(surf, fill, pos, rad)
        if line:
            d.circle(surf, ink, pos, rad, line)

    def box(surf, fill, x, y, w, h, round_=0, line=1):
        d.rect(surf, fill, (x, y, w, h), border_radius=round_)
        if line:
            d.rect(surf, ink, (x, y, w, h), line, border_radius=round_)

    # -- ходовая
    wheels = 3 if "w3" in extra else 4 if "w4" in extra or spec.get("wheeled") else 0
    track = u(0.42 if "wide" in extra else 0.34)
    for side in (-1, 1):
        ty = cy + side * (width // 2) - track // 2
        if wheels:
            wheel = length // (wheels + 1) + 2
            for i in range(wheels):
                x = back - 2 + i * (length - wheel + 4) // (wheels - 1)
                box(hull, (30, 30, 30), x, ty - 1, wheel, track + 2, 6, 0)
                box(hull, (96, 96, 90), x + 3, ty + track // 2 - 2, max(2, wheel - 6), 4, 0, 0)
            continue
        lift = u(0.14) if "tail" in extra else 0
        box(hull, black, back - 3 - lift, ty, length + 6 + lift, track, 6, 0)
        for x in range(back, front - 3, 5):
            d.line(hull, steel, (x, ty + 2), (x, ty + track - 3), 2)
        if "all_round" in extra:  # гусеница обхватывает весь корпус
            box(hull, dark, back + u(0.3), ty + track // 2 - 2, length - u(0.6), 5, 2, 0)
    body_w = width - track
    half = body_w // 2
    # -- корпус с характерным носом
    nose = look["nose"]
    if nose == "pike":
        pts = [(back, cy - half), (front - u(.7), cy - half), (front + u(.08), cy), (front - u(.7), cy + half),
               (back, cy + half)]
    elif nose == "boat":
        pts = [(back + u(.15), cy - half), (front - u(.55), cy - half), (front, cy - half // 2), (front, cy + half // 2),
               (front - u(.55), cy + half), (back + u(.15), cy + half), (back, cy + half // 2), (back, cy - half // 2)]
    elif nose == "round":
        pts = [(back, cy - half), (front - u(.4), cy - half), (front - u(.12), cy - half * 2 // 3), (front, cy),
               (front - u(.12), cy + half * 2 // 3), (front - u(.4), cy + half), (back, cy + half)]
    elif nose == "wedge":
        pts = [(back, cy - half), (cx, cy - half), (front + u(.1), cy - half // 3), (front + u(.1), cy + half // 3),
               (cx, cy + half), (back, cy + half)]
    else:
        cut = u(.12) if nose == "slope" else 0
        pts = [(back + 3, cy - half), (front - cut, cy - half), (front, cy - half + cut), (front, cy + half - cut),
               (front - cut, cy + half), (back + 3, cy + half), (back, cy + half - 3), (back, cy - half + 3)]
    poly(hull, dark, pts)
    if nose == "slope":
        d.line(hull, light, (front - u(.45), cy - half + 3), (front - u(.45), cy + half - 3), 4)
    elif nose == "pike":
        for s in (-1, 1):
            d.line(hull, light, (front - u(.7), cy + s * (half - 3)), (front - 2, cy), 4)
    elif nose == "step":
        box(hull, light, front - u(.55), cy - half + 3, u(.22), body_w - 6)
    for i in range(3):  # решётки двигателя на корме
        d.line(hull, (40, 44, 40), (back + 5 + i * 5, cy - half * 2 // 3), (back + 5 + i * 5, cy + half * 2 // 3), 2)
    for s in (-1, 1):
        box(hull, light if nose != "boat" else dark, front - u(.62), cy + s * (half - u(.22)) - 3, u(.16), 6)  # люки
        d.circle(hull, (232, 222, 160), (front - u(.16), cy + s * (half - 5)), 2)
        if "fenders" in extra or "wide" in extra:  # надгусеничные полки
            box(hull, dark, back, cy + s * (width // 2) - track // 2 + (track - 5 if s > 0 else 0), length - u(.1), 5)
        if "skirts" in extra or "schurzen" in extra:  # бортовые экраны
            y = cy + s * (width // 2 + track // 2) - (4 if s > 0 else 0)
            x0, x1 = back + 2, front - u(.4)
            box(hull, dark, x0, y, x1 - x0, 4, 1)
            for n in range(1, 4):
                d.line(hull, ink, (x0 + (x1 - x0) * n // 4, y), (x0 + (x1 - x0) * n // 4, y + 3), 1)
        if "cyl" in extra:  # баки и ящики на полках
            y = cy + s * (width // 2)
            box(hull, shade(color, .8), back + u(.1), y - 4, u(.62), 8, 4)
            d.line(hull, ink, (back + u(.3), y - 4), (back + u(.3), y + 3), 1)
        if "tools" in extra:
            d.line(hull, (110, 84, 52), (cx - u(.4), cy + s * (half - 4)), (cx + u(.3), cy + s * (half - 4)), 3)
        if "twin_side" in extra:
            box(hull, (70, 56, 44), back - 4, cy + s * half // 2 - 3, 9, 6)
    if "spare" in extra:
        for i in range(-2, 3):
            box(hull, (56, 56, 52), front - u(.3), cy + i * 6 - 2, 5, 5, 0, 0)
    if "tail" in extra:  # хвост для преодоления рвов
        box(hull, black, back - u(.32), cy - u(.16), u(.34), u(.32), 3, 0)
    if "spade" in extra:  # сошник на корме
        box(hull, (60, 62, 56), back - u(.34), cy - half - 2, u(.14), body_w + 4)
        for s in (-1, 1):
            d.line(hull, (60, 62, 56), (back, cy + s * half // 2), (back - u(.24), cy + s * half // 2), 5)
    if "side_gun" in extra:  # второе орудие в корпусе
        y = cy + u(.42)
        box(hull, (44, 48, 44), front - u(.5), y - 3, u(.8), 7)
        disc(hull, light, (front - u(.5), y), u(.22))
    if "hatches" in extra:
        for i in range(3):
            disc(hull, light, (back + u(.5) + i * u(.5), cy), u(.16), 1)

    turret = look["turret"]
    pos, rad = u(look["pos"]), u(look["rad"])
    tx = cx + pos
    bw = max(4, u(look["bw"]))
    barrel = u(look["barrel"])
    mount = tx
    # -- неподвижные рубки и открытые площадки рисуются на корпусе
    if turret.startswith("cab") or turret == "wedge_fixed":
        deep_x = {"cab_front": u(.55), "cab_rear": -u(.35), "cab_mid": u(.15)}.get(turret, u(.2))
        nose_x, tail = cx + deep_x + u(.25), max(back + 4, cx + deep_x - u(1.05))
        h = min(half - 2, max(u(.5), rad))
        if turret == "wedge_fixed":
            poly(hull, light, [(back + u(.2), cy - h), (cx - u(.2), cy - h), (front - u(.1), cy - u(.18)),
                               (front - u(.1), cy + u(.18)), (cx - u(.2), cy + h), (back + u(.2), cy + h)])
            d.line(hull, dark, (cx - u(.2), cy - h), (front - u(.1), cy - u(.18)), 4)
            d.line(hull, dark, (cx - u(.2), cy + h), (front - u(.1), cy + u(.18)), 4)
        elif "open" in extra:
            box(hull, deep, tail, cy - h, nose_x - tail, h * 2, 3, 0)
            d.lines(hull, light, False, [(tail, cy - h), (nose_x, cy - h * 2 // 3), (nose_x, cy + h * 2 // 3),
                                         (tail, cy + h)], 6)
            d.lines(hull, ink, False, [(tail, cy - h - 3), (nose_x + 3, cy - h * 2 // 3 - 2),
                                       (nose_x + 3, cy + h * 2 // 3 + 2), (tail, cy + h + 3)], 2)
        else:
            poly(hull, light, [(tail, cy - h), (nose_x - u(.32), cy - h), (nose_x + 4, cy - h // 2),
                               (nose_x + 4, cy + h // 2), (nose_x - u(.32), cy + h), (tail, cy + h)])
        side = rng.choice((-1, 1))
        disc(hull, dark, (tail + u(.3), cy + side * h // 2), max(3, u(.17)), 1)
        if "mg" in extra:
            disc(hull, dark, (tail + u(.55), cy - side * h // 2), max(2, u(.12)), 1)
            d.line(hull, black, (tail + u(.55), cy - side * h // 2), (tail + u(1.0), cy - side * h // 2), 3)
        mount = min(nose_x - u(.1), cx + u(.6))
    elif turret == "open":
        deck = pygame.Rect(back + 3, cy - half + 3, int(length * 0.66), body_w - 6)
        d.rect(hull, deep, deck)
        d.rect(hull, light, deck, 4)
        if "shells" in extra:
            for s in (-1, 1):
                for n in range(rng.randrange(2, 4)):
                    box(hull, (196, 160, 80), deck.x + 6 + n * 9, cy + s * (half - 10) - 3, 6, 7, 2)
        box(hull, dark, cx - u(.45), cy - u(.34), u(.8), u(.68), 4)  # лафет
        mount = cx

    # -- поворотная часть: ствол
    offsets = (-bw, bw) if spec is BOSS else (0,)
    if spec.get("double"):
        bw = max(4, bw * 3 // 4)
        offsets = (-bw, bw)
    elif "twin_gun" in extra:
        bw = max(3, bw * 2 // 3)
        offsets = (-bw, bw)
    start = mount if turret.startswith("cab") or turret in ("open", "wedge_fixed") else tx
    barrel = min(barrel + (u(.4) if turret.startswith("cab") else 0), size - start - 6)
    for off in offsets:
        y = cy - bw // 2 + off
        box(tur, (48, 52, 48), start, y, barrel, bw, 0, 0)
        d.line(tur, (92, 98, 90), (start, y + 1), (start + barrel, y + 1), 1)
        if "fume" in extra:  # эжектор
            box(tur, (40, 44, 40), start + barrel * 3 // 5, y - 2, u(.42), bw + 4, 3, 0)
        if look["muzzle"] == 1:
            box(tur, black, start + barrel - u(.22), y - 2, u(.24), bw + 4, 2, 0)
        elif look["muzzle"] == 2:  # двухкамерный тормоз
            for n in (0, u(.2)):
                box(tur, black, start + barrel - n - u(.12), y - 3, u(.12), bw + 6, 1, 0)

    def hatch(x, y, size_=.2):
        disc(tur, dark, (x, y), max(3, u(size_)), 1)
        d.circle(tur, black, (x, y), max(1, u(size_) // 3))

    side = rng.choice((-1, 1))
    if turret.startswith("cab") or turret == "wedge_fixed":  # только маска орудия
        if turret == "wedge_fixed":
            box(tur, dark, start + u(.55), cy - u(.14), u(.3), u(.28), 3)
        else:
            disc(tur, dark, (start, cy), max(5, u(.26)))
    elif turret == "open":
        box(tur, dark, cx - u(.2), cy - u(.28), u(.5), u(.56), 4)  # щит орудия
    else:
        if "basket" in extra:  # корзина на корме башни
            box(tur, deep, tx - rad - u(.48), cy - rad * 3 // 4, u(.56), rad * 3 // 2, 3, 2)
            for i in range(1, 4):
                d.line(tur, ink, (tx - rad - u(.48) + i * u(.14), cy - rad * 3 // 4),
                       (tx - rad - u(.48) + i * u(.14), cy + rad * 3 // 4 - 1), 1)
        mantlet = max(bw + 6, u(.36))
        if turret in ("round", "tiny", "cone"):
            disc(tur, light, (tx, cy), rad)
            if turret == "cone":
                d.circle(tur, dark, (tx, cy), rad * 2 // 3, 2)
            box(tur, dark, tx + rad - u(.1), cy - mantlet // 2, u(.2), mantlet, 3)
        elif turret == "dome":
            d.ellipse(tur, light, (tx - rad, cy - rad * 7 // 8, rad * 21 // 10, rad * 7 // 4))
            d.ellipse(tur, ink, (tx - rad, cy - rad * 7 // 8, rad * 21 // 10, rad * 7 // 4), 2)
            box(tur, dark, tx + rad, cy - mantlet // 2, u(.2), mantlet, 4)
        elif turret == "pan":  # приплюснутая литая, шире спереди
            pts = [(tx + math.cos(a) * rad * (1.12 if math.cos(a) > 0 else .92), cy + math.sin(a) * rad * .98)
                   for a in (i * math.tau / 20 for i in range(20))]
            poly(tur, light, pts)
            d.circle(tur, dark, (tx, cy), rad * 3 // 5, 2)
            box(tur, dark, tx + rad - u(.05), cy - mantlet // 2, u(.26), mantlet, 6)
        elif turret == "flat":  # «тарелка» с заострённой кормой
            pts = [(tx - rad * 1.12, cy), (tx - rad * .7, cy - rad * .72), (tx, cy - rad), (tx + rad * .72, cy - rad * .66),
                   (tx + rad, cy), (tx + rad * .72, cy + rad * .66), (tx, cy + rad), (tx - rad * .7, cy + rad * .72)]
            poly(tur, light, pts)
            box(tur, dark, tx + rad - u(.12), cy - mantlet // 2, u(.22), mantlet, 6)
        else:
            shapes = {
                "hex": [(-1, -.55), (-.35, -.95), (.5, -.8), (1, -.35), (1, .35), (.5, .8), (-.35, .95), (-1, .55)],
                "t34": [(-1.2, -.55), (-.7, -.9), (.25, -.95), (1, -.45), (1, .45), (.25, .95), (-.7, .9), (-1.2, .55)],
                "box": [(-1.05, -.9), (.85, -.9), (.95, -.75), (.95, .75), (.85, .9), (-1.05, .9)],
                "tiger": [(-.45, -.98), (.82, -.86), (.95, -.6), (.95, .6), (.82, .86), (-.45, .98), (-.95, .66),
                          (-1.1, .2), (-1.1, -.2), (-.95, -.66)],
                "panther": [(-1.15, -.6), (.3, -.95), (.9, -.62), (.9, .62), (.3, .95), (-1.15, .6)],
                "king": [(-1.45, -.52), (-.6, -.92), (.45, -.84), (1, -.42), (1, .42), (.45, .84), (-.6, .92),
                         (-1.45, .52)],
                "mouse": [(-1.15, -.8), (.7, -.8), (1.05, -.45), (1.05, .45), (.7, .8), (-1.15, .8)],
                "wedge": [(-1.3, -.7), (-.2, -.92), (.55, -.7), (1.25, -.18), (1.25, .18), (.55, .7), (-.2, .92),
                          (-1.3, .7)],
                "sherman": [(-1.2, -.5), (-.75, -.8), (.2, -.95), (.8, -.6), (1, -.3), (1, .3), (.8, .6), (.2, .95),
                            (-.75, .8), (-1.2, .5)],
                "osc": [(-1.45, -.5), (-.2, -.7), (.15, -.9), (.6, -.6), (1.2, -.28), (1.2, .28), (.6, .6), (.15, .9),
                        (-.2, .7), (-1.45, .5)],
                "open_turret": [(-.9, -.8), (.5, -.9), (1, -.4), (1, .4), (.5, .9), (-.9, .8)],
                "turret_arty": [(-1.25, -.78), (.55, -.86), (.95, -.5), (.95, .5), (.55, .86), (-1.25, .78)],
            }
            pts = [(tx + x * rad, cy + y * rad) for x, y in shapes[turret]]
            poly(tur, light, pts)
            if turret == "open_turret":  # без крыши: видно казённик
                inner = [(tx + x * rad * .68, cy + y * rad * .68) for x, y in shapes[turret]]
                poly(tur, deep, inner)
                box(tur, black, tx - u(.3), cy - u(.14), u(.55), u(.28), 2)
            elif turret == "osc":  # шов качающейся башни
                d.line(tur, ink, (tx + rad * .15, cy - rad * .9), (tx + rad * .15, cy + rad * .9), 2)
            elif turret == "wedge":
                for s in (-1, 1):
                    d.line(tur, dark, (tx + rad * .55, cy + s * rad * .66), (tx + rad * 1.2, cy + s * rad * .18), 3)
            elif turret in ("tiger", "king", "panther", "mouse"):
                box(tur, dark, int(tx + rad * .86), cy - mantlet // 2, u(.22), mantlet, 4)
        if turret != "open_turret":
            hatch(tx - rad * 2 // 5, cy + side * rad * 2 // 5, .22 if turret != "tiny" else .14)
            if rad > u(.5):
                hatch(tx + rad // 6, cy - side * rad * 2 // 5, .15)
        if "twins" in extra and turret in ("tiger", "hex"):  # командирская башенка
            disc(tur, light, (tx - rad // 2, cy + side * rad // 2), max(3, u(.22)))
        if "mg" in extra:
            x, y = tx - rad // 5, cy - side * rad // 2
            d.line(tur, black, (x, y), (x + u(.55), y), 3)
        if "tail" in extra and turret in ("round", "tiny"):
            box(tur, dark, tx - rad - u(.16), cy - rad // 2, u(.2), rad, 3)
    for n in range(marks):
        draw_symbol(tur, nation, (start + barrel - u(.35) - 3 - n * 9) * k, cy * k, 4 * k)
    if camo:
        paint_camo(hull, camo, color, tone, k)
        paint_camo(tur, camo, color, tone, k)
    small = (size * scale, size * scale)
    return (pygame.transform.smoothscale(hull, small).convert_alpha(),
            pygame.transform.smoothscale(tur, small).convert_alpha())


def draw_drop(surf, x, y, r, color=(225, 60, 45)):
    pygame.draw.circle(surf, color, (x, y + r // 3), int(r * 0.75))
    pygame.draw.polygon(surf, color, [(x - int(r * 0.7), y + 1), (x, y - r), (x + int(r * 0.7), y + 1)])


def draw_heart(surf, x, y, r, color):
    for side in (-1, 1):
        pygame.draw.circle(surf, color, (x + side * r // 2, y - r // 4), r // 2 + 1)
    pygame.draw.polygon(surf, color, [(x - r, y - r // 6), (x + r, y - r // 6), (x, y + r)])


def draw_perk(surf, kind, x, y, r):
    """значок усиления в круге радиуса r"""
    draw = pygame.draw
    kind = ICON.get(kind, kind)
    w = max(2, r // 6)
    if kind == "shell":
        draw.rect(surf, (210, 150, 60), (x - r // 3, y - r // 4, r * 2 // 3 + 1, r))
        draw.polygon(surf, (250, 215, 130), [(x - r // 3, y - r // 4), (x, y - r), (x + r // 3, y - r // 4)])
    elif kind == "heart":
        draw_heart(surf, x, y, r * 3 // 4, (90, 200, 110))
    elif kind == "drop":
        draw_drop(surf, x, y, r)
    elif kind == "turn":
        draw.arc(surf, (240, 220, 120), (x - r * 3 // 4, y - r * 3 // 4, r * 3 // 2, r * 3 // 2), 0.6, 5.6, w + 1)
        draw.polygon(surf, (240, 220, 120), [(x + r // 4, y - r), (x + r, y - r // 2), (x + r // 4, y - r // 4)])
    elif kind == "target":
        for rr in (r, r * 3 // 5):
            draw.circle(surf, (240, 100, 90), (x, y), rr, w)
        draw.circle(surf, (240, 100, 90), (x, y), max(2, r // 5))
    elif kind == "snail":
        draw.circle(surf, (170, 130, 220), (x - r // 5, y - r // 6), r * 2 // 3, w + 1)
        draw.circle(surf, (170, 130, 220), (x - r // 5, y - r // 6), r // 4, w)
        draw.line(surf, (190, 220, 130), (x - r, y + r * 2 // 3), (x + r, y + r * 2 // 3), w + 2)
    elif kind == "leaf":
        draw.ellipse(surf, (110, 180, 90), (x - r, y - r // 2, r * 2, r))
        draw.line(surf, (60, 110, 50), (x - r, y), (x + r, y), w)
    elif kind == "gear":
        for i in range(8):
            a = i * math.pi / 4
            draw.line(surf, (190, 195, 205), (x, y), (x + math.cos(a) * r, y + math.sin(a) * r), w + 2)
        draw.circle(surf, (190, 195, 205), (x, y), r * 2 // 3)
        draw.circle(surf, (50, 55, 65), (x, y), r // 4 + 1)
    elif kind == "thorns":
        for i in range(10):
            a = i * math.pi / 5
            draw.line(surf, (220, 180, 120), (x, y), (x + math.cos(a) * r, y + math.sin(a) * r), w)
        draw.circle(surf, (140, 100, 70), (x, y), r // 2)
    elif kind == "power":
        draw.rect(surf, (235, 190, 70), (x - r // 2, y - r // 4, r * 3 // 2, r // 2 + 2), border_radius=3)
        draw.rect(surf, (235, 190, 70), (x, y - r * 2 // 3, r // 2 + 2, r // 2))
        for i in (-1, 0, 1):
            draw.line(surf, (250, 230, 150), (x - r, y + i * r // 3), (x - r * 2 // 3, y + i * r // 3), w)
    elif kind == "fortune":
        for dx, dy in ((-1, -1), (1, -1), (-1, 1), (1, 1)):
            draw.circle(surf, (110, 220, 110), (x + dx * r * 2 // 5, y + dy * r * 2 // 5), r * 2 // 5 + 1)
        draw.line(surf, (70, 150, 70), (x, y), (x + r // 2, y + r), w)
    elif kind == "armor":
        pts = [(x - r * 3 // 4, y - r * 3 // 4), (x + r * 3 // 4, y - r * 3 // 4), (x + r * 2 // 3, y + r // 4),
               (x, y + r), (x - r * 2 // 3, y + r // 4)]
        draw.polygon(surf, (150, 180, 220), pts)
        draw.polygon(surf, (60, 80, 120), pts, w)
    elif kind in ("loader", "doublet"):
        for dx in ((-r // 2, r // 2) if kind == "doublet" else (0,)):
            draw.rect(surf, (230, 160, 60), (x + dx - r // 4, y - r // 3, r // 2 + 1, r))
            draw.polygon(surf, (250, 210, 120), [(x + dx - r // 4, y - r // 3), (x + dx, y - r), (x + dx + r // 4, y - r // 3)])
    elif kind == "vision":
        draw.ellipse(surf, (230, 235, 240), (x - r, y - r // 2, r * 2, r))
        draw.circle(surf, (50, 130, 210), (x, y), r * 2 // 5)
    elif kind == "vampire":
        draw_heart(surf, x, y, r * 3 // 4, (210, 50, 70))
        draw.line(surf, (255, 255, 255), (x - r // 3, y), (x + r // 3, y), w)
        draw.line(surf, (255, 255, 255), (x, y - r // 3), (x, y + r // 3), w)
    elif kind == "ghost":
        draw.circle(surf, (110, 230, 235), (x, y - r // 5), r * 2 // 3)
        draw.polygon(surf, (110, 230, 235), [(x - r * 2 // 3, y - r // 5), (x + r * 2 // 3, y - r // 5),
                     (x + r * 2 // 3, y + r), (x + r // 3, y + r // 2), (x, y + r), (x - r // 3, y + r // 2),
                     (x - r * 2 // 3, y + r)])
        for dx in (-r // 4, r // 4):
            draw.circle(surf, (20, 40, 50), (x + dx, y - r // 4), max(2, r // 7))
    else:  # безумие и инферно: вспышка
        color = (235, 60, 50) if kind == "last" else (255, 150, 40)
        pts = []
        for i in range(16):
            k = r if i % 2 == 0 else r * 0.5
            pts.append((x + math.cos(i * math.pi / 8) * k, y + math.sin(i * math.pi / 8) * k))
        draw.polygon(surf, color, pts)
        if kind == "last":
            surf.fill((255, 255, 255), (x - w // 2 - 1, y - r // 3, w + 1, r * 2 // 3))
        else:
            draw.circle(surf, (255, 235, 150), (x, y), r // 4 + 1)


def draw_part(surf, key, x, y, color):
    draw = pygame.draw
    if key == "gun":
        draw.line(surf, color, (x - 16, y + 7), (x + 17, y - 8), 5)
        draw.circle(surf, color, (x - 12, y + 5), 7)
    elif key == "turret":
        draw.ellipse(surf, color, (x - 15, y - 9, 24, 18))
        draw.line(surf, color, (x + 6, y), (x + 18, y), 4)
    elif key == "engine":
        draw.rect(surf, color, (x - 13, y - 4, 26, 14), border_radius=3)
        for i in range(3):
            surf.fill(color, (x - 11 + i * 9, y - 11, 5, 7))
    elif key == "tracks":
        draw.rect(surf, color, (x - 18, y - 8, 36, 16), 3, border_radius=8)
        for i in range(3):
            draw.circle(surf, color, (x - 10 + i * 10, y), 3)
    elif key == "ammo":
        for i in (-10, 0, 10):
            surf.fill(color, (x + i - 3, y - 5, 7, 16))
            draw.polygon(surf, color, [(x + i - 3, y - 5), (x + i, y - 12), (x + i + 3, y - 5)])
    else:  # танкист: голова, плечи и значок должности
        draw.circle(surf, color, (x - 5, y - 6), 6)
        draw.rect(surf, color, (x - 15, y + 1, 20, 11), border_top_left_radius=9, border_top_right_radius=9)
        bx, by = x + 11, y - 1
        if key == "commander":
            draw.polygon(surf, color, [(bx, by - 8), (bx + 3, by - 2), (bx + 8, by - 2), (bx + 4, by + 2),
                                       (bx + 6, by + 8), (bx, by + 4), (bx - 6, by + 8), (bx - 4, by + 2),
                                       (bx - 8, by - 2), (bx - 3, by - 2)])
        elif key == "gunner":
            draw.circle(surf, color, (bx, by), 6, 2)
            draw.line(surf, color, (bx - 9, by), (bx + 9, by), 2)
            draw.line(surf, color, (bx, by - 9), (bx, by + 9), 2)
        elif key == "driver":
            draw.circle(surf, color, (bx, by), 8, 3)
            draw.line(surf, color, (bx - 7, by), (bx + 7, by), 2)
            draw.line(surf, color, (bx, by), (bx, by + 7), 2)
        else:
            surf.fill(color, (bx - 4, by - 3, 8, 12))
            draw.polygon(surf, color, [(bx - 4, by - 3), (bx, by - 10), (bx + 4, by - 3)])


class Spot:
    """точка на карте, из которой проверяется обзор"""

    def __init__(self, x, y):
        self.x, self.y = x, y


class Tank:
    def __init__(self, cls, team, pos, name, color, mods=(), player=False, equip=(), crew=None):
        spec = ALL[cls]
        st = stats_of(spec, mods, equip, crew)
        self.cls, self.spec, self.team, self.name, self.player = cls, spec, team, name, player
        self.color = color
        self.home = pos
        self.lives, self.blood, self.perks, self.blast_cool = 1, 0, set(), 0.0
        self.fixed = spec["kind"] in ("t", "a")  # башня не вращается
        self.r = spec["r"]
        self.maxhp = int(st["hp"])
        self.dmg, self.speed, self.reload = st["dmg"], st["speed"], st["reload"]
        self.turn, self.tturn, self.view = st["turn"], st["tturn"], st["view"]
        self.taken = st["taken"]
        self.camo, self.camo_move = st["camo"], st["camo_move"]
        self.marks = 0
        self.base_hp = self.maxhp
        self.skill = skill_of(spec) if spec is not BOSS else None
        self.dealt = 0
        self.kills = 0
        self.spawn(pos)

    def spawn(self, pos):
        self.x, self.y = self.last = pos
        self.hp = self.maxhp
        self.angle = self.turret = math.atan2(CENTER[1] - self.y, CENTER[0] - self.x)
        self.v = 0.0
        self.w = 0.0
        self.back = False
        self.driving = False
        self.cool = self.total = 1.0
        self.guns, self.salvo, self.gap = [1.0, 1.0], False, 0.0  # два ствола двухствольного танка
        self.drum = self.loaded = self.spec.get("drum", 0)
        self.mm = armor_mm(self.spec)
        self.layout = module_layout(self.spec)
        self.mind, self.temper = 0.6, "calm"  # умение бота и его характер
        self.burning, self.burn_tick, self.burn_by, self.ext_cool = 0.0, 0.0, None, 0.0
        self.fireproof = 0.0  # пенный огнетушитель
        self.rammed = {}  # когда с кем в последний раз сталкивались
        self.protect = 0.0  # защита сразу после возрождения
        self.fast, self.quick, self.keen = 1.0, 1.0, 1.0  # прибавки от снаряжения
        self.last_used = False
        self.buff = dict(dash=0.0, rapid=0.0, shield=0.0, smoke=0.0, slow=0.0)
        self.slow_power = 0.0
        self.skill_cool = 5.0
        self.state = dict.fromkeys(PARTS + CREWMEN, 0)
        self.fix_in = dict.fromkeys(PARTS + CREWMEN, 0.0)
        self.seen = {}
        self.by_player = 0.0
        self.ghost = None
        self.react, self.strafe, self.cover = 0.5, random.choice((-1, 1)), None
        self.shelled = 0.0
        self.lane, self.wp, self.hold = None, 0, 2
        self.fired = 0.0
        self.queue = 0
        self.queue_t = 0.0
        self.path = []
        self.think = random.random() * 0.6
        self.target = None
        self.prey = None  # за кем едет бот в выживании и боссе
        self.memory, self.alarm, self.pause, self.lead_k, self.scan = None, None, 0.0, 1.0, 0.0
        self.goal = None
        self.error = 0.0
        self.stuck = 0
        self.reverse = 0.0
        self.respawn = 0.0

    def gun_wait(self):
        """сколько ждать до выстрела двухствольному: залпу нужны оба ствола, очереди — любой"""
        return max(max(self.guns) if self.salvo else min(self.guns), self.gap)

    def mobility(self):
        """множители скорости и поворота корпуса"""
        s = self.state
        engine, tracks, driver = s["engine"], s["tracks"], (1.0, 0.75)[s["driver"]]
        return ((1.0, 0.65, 0.0)[engine] * (1.0, 0.7, 0.0)[tracks] * driver * self.fast * (1 + self.perk("power"))
                * (2.0 if self.buff["dash"] > 0 else 1.0) * (1 - self.slow_power if self.buff["slow"] > 0 else 1.0),
                (1.0, 0.85, 0.0)[engine] * (1.0, 0.7, 0.0)[tracks] * driver * (1 + self.perk("agility")))

    def perk(self, kind):
        """сила купленного усиления; из двух уровней действует старший"""
        return max((PERKS[k][4] for k in self.perks if PERKS[k][3] == kind), default=0)

    def traverse(self):
        return (1.0, 0.5, 0.0)[self.state["turret"]] * (1.0, 0.65, 0.3)[self.state["gunner"]] * (1 + self.perk("turret"))

    def reload_factor(self):
        s = self.state
        return (1.0, 1.25, 1.0)[s["gun"]] * (1.0, 1.35)[s["loader"]] * (1.0, 1.4, 1.0)[s["ammo"]] * self.quick \
            * (1 - self.perk("loader")) * (1 - self.perk("berserk")) * (0.5 if self.buff["rapid"] > 0 else 1.0)

    def spread(self):
        return (0.0, 0.05, 0.0)[self.state["gun"]] + (0.0, 0.03, 0.08)[self.state["gunner"]]

    def sight_range(self):
        return self.view * (1.0, 0.85)[self.state["commander"]] * self.keen * (1 + self.perk("vision"))

    @property
    def alive(self):
        return self.hp > 0


class Battle:
    def __init__(self, game, mode, map_id, diff_id):
        self.game, self.mode = game, mode
        self.save = save = game.save
        self.muted = False  # бой, из которого игрок вышел, идёт беззвучно
        self.diff = DIFFS[diff_id]
        self.theme = MAPS[map_id]
        self.grid = make_map(self.theme, 0.6 if mode == "boss" else 1.0)
        self.crate_hp = {}
        self.chunks = {}  # куски земли рисуются по мере надобности
        self.pending = None
        self.bush = make_bush(self.theme)
        self.minimap = pygame.Surface((COLS * MINI, ROWS * MINI)).convert()
        self.redraw_minimap()

        self.tanks = []
        self.tid = save["tank_id"]
        cls = BY_ID[self.tid]
        spec = CLASSES[cls]
        self.tier = spec["tier"]
        my_color = NATIONS[spec["nation"]][1] if save["camo"] == 0 else camo_color(save["camo"])
        ally_color, foe_color = (86, 150, 120), (188, 104, 78)
        if save["camo"] in (4, 14):
            foe_color = (122, 96, 160)
        self.ally_color, self.foe_color = ally_color, foe_color
        start = SPAWN_FFA[5] if mode == "ffa" else SPAWN_A[0]
        self.player = Tank(cls, 0, tile_center(*start), "Вы", my_color, save["mods"].get(self.tid, []), True,
                           save["equip"].get(self.tid, []), save["crew"].get(spec["kind"], {}))
        self.player.marks = save["marks"].get(self.tid, 0)
        self.stats = dict(shots=0, hits=0, pens=0, taken=0, blocked=0, spotted=0, assist=0)
        self.lamp = 0.0
        self.moe_info = None
        self.tanks.append(self.player)
        if mode in ("capture", "team", "revive"):
            used = {cls}

            def pick(tier, arty=False):  # случайная машина, по возможности без повторов в бою
                pool = [i for i, c in enumerate(CLASSES)
                        if c["tier"] == tier and not c["cat"] and (c["kind"] == "a") == arty]
                i = random.choice([i for i in pool if i not in used] or pool)
                used.add(i)
                return i

            def near():  # ваш уровень или на один выше или ниже
                return max(1, min(10, self.tier + random.choice((-1, 0, 0, 1))))
            squad = [pick(near()) for _ in range(4)]
            if CLASSES[cls]["kind"] != "a" and random.random() < 0.6:  # не больше одной арты в команде
                squad[random.randrange(4)] = pick(max(4, near()), True)
            for i, c in enumerate(squad):
                self.add_bot(0, SPAWN_A[i + 1], ally_color, c)
            # враги случайные; для честного боя совпадают только уровни и число арты
            for i, c in enumerate([cls] + squad):
                foe = pick(CLASSES[c]["tier"], CLASSES[c]["kind"] == "a")
                self.add_bot(1, SPAWN_B[i], foe_color, foe)
        elif mode == "ffa":
            spots = [p for p in SPAWN_FFA if p != start]
            colors = [(188, 104, 78), (122, 96, 160), (80, 130, 190), (190, 170, 80),
                      (150, 150, 150), (200, 120, 160), (90, 170, 170)]
            for i in range(7):
                self.add_bot(i + 1, spots[i], colors[i])
        elif mode == "waves":
            for i in (1, 2):
                self.add_bot(0, SPAWN_A[i], ally_color)
        else:
            for i in (1, 2, 3, 4):
                self.add_bot(0, SPAWN_A[i], ally_color)
            scale = (1 + 0.34 * (self.tier - 1)) / 1.85
            boss = Tank(len(CLASSES), 1, tile_center(*SPAWN_B[0]), "КОЛОСС", (150, 56, 60))
            boss.maxhp = boss.hp = int(BOSS["hp"] * scale * (0.7, 0.95, 1.3)[diff_id])
            boss.dmg *= scale
            boss.mm, boss.pen_tier = armor_mm(boss.spec, self.tier), self.tier
            self.tanks.append(boss)
            self.boss = boss
            for i in (1, 2):
                self.add_bot(1, SPAWN_B[i], foe_color)

        self.blood_clock = 0.0
        self.icon_key, self.icon_row = None, None
        self.offer, self.chosen = [], set()
        self.mines, self.strikes, self.smokes = [], [], []
        if mode == "revive":
            for t in self.tanks:
                t.lives = LIVES
        self.shells, self.parts, self.texts, self.wrecks = [], [], [], []
        self.capture = [0.0, 0.0]
        self.score = {}
        self.wave = 0
        self.wave_wait = 2.0
        self.intro, self.lineup_art = 0.0, {}
        self.lobs, self.arty_map, self.arty_aim = [], False, None
        self.lock, self.view_at = None, (0, 0)
        self.deaths = 0
        self.owner = game.accounts.current
        self.rec = dict(map=map_id, grid=[list(row) for row in self.grid], tanks=[], frames=[], events=[],
                        breaks=[])
        self.rec_ids, self.rec_clock = {}, REPLAY_STEP
        self.trails, self.traced, self.small_chunks = [], [], {}
        self.time = {"capture": 540, "team": 540, "ffa": 540, "waves": 960, "boss": 480, "revive": 480}[mode]
        self.full_time = self.time
        self.vis_timer = 0.0
        self.shake = 0.0
        self.path_budget = 1
        self.result = None
        self.reason = ""
        self.got_xp = self.got_silver = self.got_free = self.got_tokens = 0
        self.daily = False
        self.new_awards = []
        self.got_gold = 0
        load = save["load"].get(self.tid, DEFAULT_LOAD)
        self.ap_price = AP_PRICE * self.tier
        self.stock = list(load)
        self.stock[1] = min(load[1], save["silver"] // self.ap_price)  # бронебойные только по карману
        self.stock[0] += load[1] - self.stock[1]
        self.ammo = next((i for i, n in enumerate(self.stock) if n), 0)
        self.ap_spent = 0
        self.start_gear(save)
        self.ricochets = 0
        self.message = dict((m[0], m[2]) for m in MODES)[mode]
        self.msg_time = 4.0
        self.focus = self.player
        self.cam_off = [0.0, 0.0]
        self.origin = (0, 0)
        self.gain = (0, 0)

    def sound(self, name, vol=1.0):
        if not self.muted:
            self.game.audio.play(name, vol)

    def match_class(self, tier=None):
        """соперники и союзники: половина вашего уровня, остальные на один выше или ниже"""
        tier = tier or max(1, min(10, self.tier + random.choice((-1, 0, 0, 1))))
        return random.choice([i for i, c in enumerate(CLASSES)
                              if c["tier"] == tier and not c["cat"] and c["kind"] != "a"])

    def add_bot(self, team, spot, color, cls=None):
        if cls is None:
            cls = self.match_class()
        taken = {o.name for o in self.tanks}
        nick = random.choice([n for n in NICKS if n not in taken] or NICKS)
        t = Tank(cls, team, tile_center(*spot), nick, color, ("g1", "t1", "e1"))
        t.mind = random.triangular(0.15, 1.0, 0.6)
        t.temper = random.choice(("rush", "calm", "calm", "careful"))
        if random.random() < CAMO_CHANCE:
            t.color = camo_color(random.randrange(1, len(CAMOS)))
        self.tanks.append(t)
        return t

    def chunk(self, cx, cy):
        """кусок земли; старые давно не нужные куски выбрасываются"""
        img = self.chunks.pop((cx, cy), None)
        if img is None:
            img = pygame.Surface((CHUNK_PX, CHUNK_PX)).convert()
            for r in range(cy * CHUNK, min(ROWS, (cy + 1) * CHUNK)):
                for c in range(cx * CHUNK, min(COLS, (cx + 1) * CHUNK)):
                    draw_tile(img, self.grid, c, r, self.theme, cx * CHUNK_PX, cy * CHUNK_PX)
            while len(self.chunks) >= 56:
                del self.chunks[next(iter(self.chunks))]
        self.chunks[(cx, cy)] = img
        return img

    def draw_ground(self, surf, ox, oy):
        x0, x1 = ox // CHUNK_PX, (ox + W - 1) // CHUNK_PX
        y0, y1 = oy // CHUNK_PX, (oy + H - 1) // CHUNK_PX
        for cy in range(y0, y1 + 1):
            for cx in range(x0, x1 + 1):
                surf.blit(self.chunk(cx, cy), (cx * CHUNK_PX - ox, cy * CHUNK_PX - oy))
        # по одному соседнему куску за кадр заранее, чтобы на краю не было рывка
        for cy in range(max(0, y0 - 1), min((ROWS - 1) // CHUNK, y1 + 1) + 1):
            for cx in range(max(0, x0 - 1), min((COLS - 1) // CHUNK, x1 + 1) + 1):
                if (cx, cy) not in self.chunks:
                    self.chunk(cx, cy)
                    return

    def mini_cell(self, c, r):
        cols = {EMPTY: shade(self.theme["ground"], 0.75), ROCK: self.theme["rock"], CRATE: (164, 120, 70),
                BUSH: self.theme["leaf"][1], WATER: (66, 112, 142), ICE: (166, 206, 228),
                HOUSE: (156, 82, 62), ROAD: shade(self.theme["ground"], 1.15)}
        self.minimap.fill(cols[self.grid[r][c]], (c * MINI, r * MINI, MINI, MINI))

    def redraw_minimap(self):
        for r in range(ROWS):
            for c in range(COLS):
                self.mini_cell(c, r)

    def tile_at(self, x, y):
        c, r = int(x // TILE), int(y // TILE)
        if 0 <= c < COLS and 0 <= r < ROWS:
            return self.grid[r][c]
        return ROCK

    def los(self, a, b):
        dx, dy = b.x - a.x, b.y - a.y
        steps = int(math.hypot(dx, dy) / 22) + 1
        grid, ax, ay = self.grid, a.x, a.y
        for i in range(1, steps):
            k = i / steps
            c, r = int((ax + dx * k) // TILE), int((ay + dy * k) // TILE)
            if 0 <= c < COLS and 0 <= r < ROWS and grid[r][c] in WALLS:
                return False
        return True

    def sees(self, team, t):
        return t.seen.get(team, 0) > 0

    def visible(self, t):
        return t.player or t.team == 0 or self.sees(0, t)

    def volume_at(self, x, y):
        return clamp(1.15 - math.hypot(x - self.player.x, y - self.player.y) / 1100, 0, 1)

    def say(self, msg, dur=2.5):
        self.message, self.msg_time = msg, dur

    def record(self):
        """кадр для реплея: где кто стоит и что летит"""
        self.rec_clock = 0.0
        rows = []
        for t in self.tanks:
            if not t.alive:
                continue
            i = self.rec_ids.get(t)
            if i is None:
                i = self.rec_ids[t] = len(self.rec["tanks"])
                self.rec["tanks"].append([ALL[t.cls]["id"], list(t.color), t.name, t.team, t.maxhp, t.marks])
            rows.append([i, int(t.x), int(t.y), int(math.degrees(t.angle)) % 360,
                         int(math.degrees(t.turret)) % 360, int(math.ceil(t.hp)), 1 if t.burning > 0 else 0])
        shells = [[int(q[0]), int(q[1]), int(q[2]), int(q[3]), q[6]] for q in self.shells]
        self.rec["frames"].append([rows, shells])

    def keep_replay(self):
        """законченный бой уходит в реплеи того, кто его играл"""
        if not self.owner or len(self.rec["frames"]) < 2:
            return
        self.record()
        entry = dict(when=datetime.datetime.now().strftime("%d.%m %H:%M"), mode=self.mode,
                     map=self.theme["name"], tank=CLASSES[BY_ID[self.tid]]["name"], result=self.result,
                     dealt=int(self.player.dealt), kills=self.player.kills, fav=False)
        replay_add(self.owner, entry, self.rec)

    def burst(self, x, y, n, color, speed, life):
        if n >= 14:
            self.rec["events"].append([len(self.rec["frames"]), int(x), int(y), n, list(color)])
        high = self.save["fx"]
        if not high:
            n //= 3
        limit = 80 if high else 30
        for _ in range(n):
            if len(self.parts) >= limit:
                break
            a, s = random.random() * math.tau, random.uniform(0.2, 1) * speed
            t = random.uniform(0.4, 1) * life
            self.parts.append([x, y, math.cos(a) * s, math.sin(a) * s, t, t, color, random.randint(5, 12)])

    # -- стрельба и урон
    def take_ammo(self):
        """снимает один снаряд из боезапаса игрока и возвращает его вид"""
        if not any(self.stock):
            self.stock[0] = 10
            self.say("Боезапас пуст: подвезли обычные снаряды", 2.0)
        if not self.stock[self.ammo]:
            self.next_ammo()
        kind = self.ammo
        self.stock[kind] -= 1
        if kind == 1:
            self.ap_spent += self.ap_price
            self.save["silver"] = max(0, self.save["silver"] - self.ap_price)
        if not self.stock[kind]:
            self.next_ammo()
        return kind

    def fire_arty(self, t, x, y):
        """навесной выстрел: снаряд летит поверх стен и взрывается в точке прицела"""
        if self.intro > 0 or not t.alive or t.cool > 0 or self.result is not None:
            return False
        if t.state["gun"] == 2:
            if t.player:
                self.say("Орудие сломано, стрелять нельзя", 1.5)
            return False
        d = math.hypot(x - t.x, y - t.y)
        reach = t.spec["range"]
        if d > reach:  # дальше орудие не достаёт
            x, y, d = t.x + (x - t.x) * reach / d, t.y + (y - t.y) * reach / d, reach
        t.cool = t.reload * t.reload_factor()
        if t.drum:
            if t.loaded <= 0:
                t.loaded = t.drum
            t.loaded -= 1
            if t.loaded:
                t.cool = t.spec["gap"]
        t.total = t.cool
        t.fired = 3.0
        kind, dmg, blast = 0, t.dmg, t.spec["blast"]
        if t.player:
            kind = self.take_ammo()
            self.stats["shots"] += 1
            if kind == 1:  # бронебойный: только прямое попадание, зато сильнее
                dmg, blast = dmg * 1.3, 0
            elif kind == 2:
                blast = blast + 70
            self.shake = 0.3
        flight = arty_flight(d)
        self.lobs.append([x, y, flight, flight, t, dmg, blast, t.x, t.y])
        a = math.atan2(y - t.y, x - t.x)
        t.turret = t.angle = a  # орудие смотрит туда, куда стреляет
        self.burst(t.x + math.cos(t.angle) * t.r, t.y + math.sin(t.angle) * t.r, 14, (255, 214, 120), 200, 0.35)
        self.sound("boom", self.volume_at(t.x, t.y) * 0.8)
        self.traced.append([t.x, t.y, 9.0, t])  # по трассеру видно, откуда стреляли
        if not t.player:  # после выстрела меняем позицию, чтобы не накрыли
            t.shelled, t.cover, t.think = 5.0, None, 0.0
        return True

    def update_lobs(self, dt):
        keep = []
        for lob in self.lobs:
            lob[2] -= dt
            if lob[2] > 0:
                keep.append(lob)
                continue
            x, y, _, _, src, dmg, blast = lob[:7]
            self.trails.append([lob[7], lob[8], x, y, 4.0, src.team])
            self.burst(x, y, 30 if blast else 8, (255, 150, 50), (blast or 40) * 2.4, 0.5)
            self.burst(x, y, 16 if blast else 4, (80, 74, 66), blast or 40, 0.9)
            self.sound("boom", self.volume_at(x, y))
            if not blast:  # бронебойный: урон только тому, в кого попали
                hit = [t for t in self.tanks if t.alive and t.team != src.team
                       and math.hypot(t.x - x, t.y - y) < t.r + 18]
                if hit:
                    t = min(hit, key=lambda t: math.hypot(t.x - x, t.y - y))
                    if src.player:
                        self.stats["hits"] += 1
                        self.stats["pens"] += 1
                    self.hurt(t, dmg * random.uniform(0.88, 1.12), src, "в борт")
                    self.crit(t, "side", src, 0.5)
                    if not t.player:
                        t.shelled, t.cover, t.think = 5.0, None, 0.0
            for t in self.tanks:
                if blast and t.alive and t.team != src.team:
                    d = max(0, math.hypot(t.x - x, t.y - y) - t.r)
                    if d < blast:
                        if src.player:
                            self.stats["hits"] += 1
                            self.stats["pens"] += 1
                        self.hurt(t, dmg * (1 - 0.7 * d / blast) * random.uniform(0.85, 1.15), src, "взрыв")
                        if not t.player:  # попали под арту: меняем место
                            t.shelled, t.cover, t.think = 5.0, None, 0.0
                        self.crit(t, "side", src, 0.5 if d == 0 else 0.2)
            for r in range(int((y - blast) // TILE), int((y + blast) // TILE) + 1):
                for c in range(int((x - blast) // TILE), int((x + blast) // TILE) + 1):
                    if 0 <= c < COLS and 0 <= r < ROWS and self.grid[r][c] == CRATE:
                        if math.hypot(tile_center(c, r)[0] - x, tile_center(c, r)[1] - y) < blast:
                            self.break_tile(c, r)
        self.lobs = keep

    def open_arty_map(self):
        """прицел артиллерии: вид на поле боя сверху"""
        p = self.player
        if not p.alive or self.intro > 0:
            return
        self.arty_map = True
        seen = [e for e in self.tanks if e.team != p.team and e.alive and self.sees(p.team, e)
                and math.hypot(e.x - p.x, e.y - p.y) <= p.spec["range"]]
        if seen:  # прицел сразу на ближайшем замеченном враге
            e = min(seen, key=lambda e: math.hypot(e.x - p.x, e.y - p.y))
            self.arty_aim = (e.x, e.y)
        elif not self.arty_aim:
            d = math.hypot(CENTER[0] - p.x, CENTER[1] - p.y) or 1
            k = min(1.0, p.spec["range"] / d)
            self.arty_aim = (p.x + (CENTER[0] - p.x) * k, p.y + (CENTER[1] - p.y) * k)

    def set_aim(self, x, y):
        """переносит прицел, не дальше дальности орудия и краёв карты"""
        p = self.player
        x, y = clamp(x, 0, WW), clamp(y, 0, WH)
        d = math.hypot(x - p.x, y - p.y)
        if d > p.spec["range"]:
            x, y = p.x + (x - p.x) * p.spec["range"] / d, p.y + (y - p.y) * p.spec["range"] / d
        self.arty_aim = (x, y)

    def turn_gun(self, t, x, y, dt):
        """арта доворачивает корпус с орудием на точку прицела"""
        want = math.atan2(y - t.y, x - t.x)
        diff = angdiff(want, t.angle)
        t.angle += math.copysign(min(abs(diff), t.turn * 1.6 * t.mobility()[1] * dt), diff)
        t.turret = t.angle
        return abs(angdiff(want, t.angle))

    def fire(self, t):
        if self.intro > 0 or not t.alive or t.cool > 0 or t.queue:
            return
        if t.state["gun"] == 2:
            if t.player:
                self.say("Орудие сломано, стрелять нельзя", 1.5)
            return
        slow = 1.0 if t.team == 0 or self.mode in ("capture", "team", "revive", "ffa") else self.diff[2]
        t.cool = t.reload * slow * t.reload_factor()
        if t.spec.get("double"):
            self.fire_double(t, slow)
            return
        if t.drum:
            if t.loaded <= 0:
                t.loaded = t.drum
            t.loaded -= 1
            if t.loaded:  # в барабане ещё есть снаряды: короткая пауза
                t.cool = t.spec["gap"] * slow
        t.total = t.cool
        kind = self.take_ammo() if t.player else 0
        t.queue = t.spec.get("burst", 1) - 1 + ("doublet" in t.perks)
        t.queue_t = 0.22
        blast = "inferno" in t.perks and t.blast_cool <= 0
        if blast:
            t.blast_cool = 40.0
        self.launch(t, kind, blast)

    def fire_double(self, t, slow):
        reload = t.reload * slow * t.reload_factor()
        salvo = t.salvo
        if not t.player:  # боты бьют залпом, когда готовы оба ствола, и то не всегда
            salvo = max(t.guns) <= 0 and random.random() < 0.5
        if salvo:
            barrels = (0, 1)
            t.guns = [reload + SALVO_EXTRA, reload + SALVO_EXTRA]
        else:
            barrels = (0,) if t.guns[0] <= t.guns[1] else (1,)
            t.guns[barrels[0]] = reload
        t.gap = BARREL_GAP
        t.cool = t.total = t.gun_wait()
        t.queue, t.queue_t = t.spec.get("burst", 1) - 1 + ("doublet" in t.perks), 0.22
        for i in barrels:
            self.launch(t, self.take_ammo() if t.player else 0, side=(-1, 1)[i])

    def toggle_salvo(self):
        p = self.player
        if p.alive and p.spec.get("double"):
            p.salvo = not p.salvo
            p.cool = p.total = max(0.0, p.gun_wait())
            self.say("Залп из двух орудий" if p.salvo else "Огонь по очереди", 1.5)

    def sighted(self, t, angle, reach=900):
        """первый видимый враг на линии ствола"""
        best, found = reach, None
        dx, dy = math.cos(angle), math.sin(angle)
        for e in self.tanks:
            if e.team != t.team and e.alive and self.sees(t.team, e):
                along = (e.x - t.x) * dx + (e.y - t.y) * dy
                if 0 < along < best and abs((e.y - t.y) * dx - (e.x - t.x) * dy) < e.r and self.los(t, e):
                    best, found = along, e
        return found

    def launch(self, t, kind, blast=False, side=0):
        t.fired = 2.5
        if not t.player and kind == 0 and t.spec["kind"] != "a":
            e = self.sighted(t, t.turret)
            if e and self.verdict(t, e, t.turret + math.pi, 0) == 0:
                kind = 2  # обычным не взять: стреляем фугасом
        if t.player:
            self.stats["shots"] += 1
        a = t.turret + random.uniform(-t.spread(), t.spread())
        mx, my = t.x + math.cos(a) * t.r * 1.7, t.y + math.sin(a) * t.r * 1.7
        mx, my = mx - math.sin(a) * side * t.r * 0.3, my + math.cos(a) * side * t.r * 0.3
        if self.tile_at(mx, my) in (ROCK, HOUSE):
            mx, my = t.x, t.y
        arty = t.spec["kind"] == "a"
        speed = shell_speed(t.spec) * (1 + t.perk("shellspeed"))
        # дальность прежняя: быстрый снаряд летит меньше по времени
        life = (700 if arty or t.spec.get("splash") else 900) / shell_speed(t.spec)
        splash = t.spec.get("splash", 0) + t.perk("shrapnel")
        dmg = t.dmg * (0.75 if "doublet" in t.perks else 1.0)
        if kind == 1:
            dmg *= 1.3
        elif kind == 2:
            splash, dmg = splash + 110, dmg * 0.9
        if arty:  # у арты взрыв есть у обычного и фугаса, бронебойный бьёт только в цель
            splash = 0 if kind == 1 else splash + t.spec["blast"] * (0.5 if kind == 0 else 0.4)
        if blast:  # взрывной снаряд «Инферно»
            kind, splash, dmg = 2, splash + 120, t.dmg * 2
        self.shells.append([mx, my, math.cos(a) * speed, math.sin(a) * speed, t, life, kind, dmg, splash])
        self.burst(mx, my, 6, (255, 214, 120), 180, 0.2)
        self.sound("shot", self.volume_at(t.x, t.y))
        if t.player:
            self.shake = 0.12

    def nearest_foe(self, t, reach=750, need_los=True):
        best, found = reach, None
        for e in self.tanks:
            if e.team != t.team and e.alive and self.sees(t.team, e):
                d = math.hypot(e.x - t.x, e.y - t.y)
                if d < best and (not need_los or self.los(t, e)):
                    best, found = d, e
        return found

    def lead_angle(self, p, e):
        """упреждение: снаряд летит не мгновенно"""
        lead = math.hypot(e.x - p.x, e.y - p.y) / (shell_speed(p.spec) * (1 + p.perk('shellspeed')))
        return math.atan2(e.y + math.sin(e.angle) * e.v * lead - p.y, e.x + math.cos(e.angle) * e.v * lead - p.x)

    def assist(self, p, aim):
        """доводка: если ствол почти на враге, он встаёт точно с упреждением"""
        best, found = 0.13, aim
        for e in self.tanks:
            if e.team != p.team and e.alive and self.sees(p.team, e) and math.hypot(e.x - p.x, e.y - p.y) < 800:
                goal = self.lead_angle(p, e)
                off = abs(angdiff(goal, aim))
                if off < best:
                    best, found = off, goal
        return found

    def tap_lock(self, x, y):
        """касание вражеского танка захватывает его, повторное отпускает"""
        ox, oy = self.view_at
        for e in self.tanks:
            if e.team != self.player.team and e.alive and self.sees(self.player.team, e) \
                    and math.hypot(e.x - ox - x, e.y - oy - y) < e.r + 34:
                self.lock = None if self.lock is e else e
                return

    def auto_aim(self):
        p = self.player
        if p.cool > 0 or not p.alive:
            return
        e = self.lock or self.nearest_foe(p)
        if e:
            goal = self.lead_angle(p, e)
            if p.fixed and abs(angdiff(goal, p.angle)) > GUN_ARC:
                if not p.driving and p.mobility()[1] > 0:  # сначала развернуть корпус, потом выстрелить
                    self.pending = [e, 2.0]
                    return
            elif p.traverse() >= 1.0:
                p.turret = goal
            elif p.traverse() > 0:  # подбитая башня поворачивается не мгновенно
                self.pending = [e, 2.5]
                return
        self.pending = None
        self.fire(p)

    def turn_and_fire(self, dt):
        """выстрел ПТ-САУ, отложенный до разворота корпуса"""
        p, e = self.player, self.pending[0]
        self.pending[1] -= dt
        if not p.alive or not e.alive or (p.driving and p.fixed) or self.pending[1] <= 0:
            self.pending = None
            return
        goal = self.lead_angle(p, e)
        self.aim_turret(p, goal, p.tturn * 1.5, dt)
        if abs(angdiff(goal, p.turret)) < 0.05:
            self.pending = None
            self.fire(p)

    def hurt(self, t, amount, src, label=""):
        if not t.alive or self.result is not None:
            return
        if t.protect > 0:
            amount *= 0.5
        if src.team != 0:
            amount *= self.diff[3]
        if src.perks and src is not t:
            far = math.hypot(t.x - src.x, t.y - src.y)
            amount *= (1 + src.perk("damage")
                       + (src.perk("hunter") if t.hp < t.maxhp * 0.4 else 0)
                       + (src.perk("opener") if t.hp > t.maxhp * 0.9 else 0)
                       + (src.perk("close") if far < 300 else 0)
                       + (src.perk("sniper") if far > 350 else 0)
                       + (src.perk("rage") if src.hp < src.maxhp * 0.35 else 0))
            if src.perk("slow"):
                t.buff["slow"], t.slow_power = 2.0, src.perk("slow")
        if t.buff["shield"] > 0:
            amount *= 0.35
        if abs(t.v) < 10:
            amount *= 1 - t.perk("bulwark")
        amount = min(int(amount * t.taken * (1 - t.perk("armor"))), int(math.ceil(t.hp)))
        if amount <= 0:
            return
        if amount >= t.hp and self.last_stand(t):
            amount = max(0, int(t.hp) - 1)
            t.hp = 1 + amount
        t.hp -= amount
        src.dealt += amount
        if not t.player and src is not t:  # бот замечает, откуда прилетело
            t.alarm = [src.x + random.uniform(-90, 90), src.y + random.uniform(-90, 90), 4.0]
        if src.alive and src is not t:
            src.hp = min(src.maxhp, src.hp + amount * src.perk("vampire"))
            if t.perk("thorns"):
                src.hp = max(min(src.hp, 1), src.hp - amount * t.perk("thorns"))
        if t.player:
            self.stats["taken"] += amount
        elif src.team == 0 and not src.player and t.by_player > 0 \
                and (math.hypot(t.x - src.x, t.y - src.y) > src.view * (1 - t.camo) or not self.los(src, t)):
            self.stats["assist"] += amount  # союзник бил по вашему засвету
        if t.player or src.player:
            color = (255, 110, 90) if t.player else (255, 226, 120)
            self.texts.append([t.x, t.y - 40, "-%d %s" % (amount, label), color, 1.1])
        if t.player:
            self.shake = 0.3
        if t.hp < 1:
            self.kill(t, src)

    def last_stand(self, t):
        """«Последнее безумие»: один раз за жизнь смертельный урон не убивает"""
        if "last" not in t.perks or t.last_used:
            return False
        t.last_used = True
        self.texts.append([t.x, t.y - 62, "Последнее безумие!", (255, 90, 90), 1.6])
        return True

    def buy_perk(self, t, key):
        price = PERK_PRICE[PERKS[key][1]]
        if key in t.perks or t.blood < price:
            return False
        t.blood -= price
        t.perks.add(key)
        t.maxhp = int(t.base_hp * (1 + t.perk("vitality") + t.perk("titan")))
        return True

    def buy_chosen(self):
        """выбранные карточки покупаются, когда кончился отсчёт"""
        for key in sorted(self.chosen, key=lambda k: -PERKS[k][1]):
            if self.buy_perk(self.player, key):
                self.say("Получено: " + PERKS[key][0], 2.5)
        self.chosen = set()

    # -- способности (только «Возрождение»)
    def use_skill(self, t):
        if self.mode != "revive" or not t.alive or not t.skill or t.skill_cool > 0 or self.result is not None:
            return
        kind = t.skill
        if kind == "АРТУДАР":
            e = self.nearest_foe(t, 800, need_los=False)
            if not e:
                if t.player:
                    self.say("Артудар: врага не видно", 1.5)
                return
            for i in range(5):
                off = 0 if i == 0 else 90
                self.strikes.append([e.x + random.uniform(-off, off), e.y + random.uniform(-off, off),
                                     1.1 + i * 0.25, t])
        elif kind == "РЫВОК":
            t.buff["dash"] = 3.0
        elif kind == "ШКВАЛ":
            t.buff["rapid"] = 5.0
            t.cool = min(t.cool, 0.3)
            t.guns = [min(g, 0.3) for g in t.guns]
        elif kind == "ЩИТ":
            t.buff["shield"] = 4.0
        elif kind == "ДЫМ":
            t.buff["smoke"] = 5.0
            t.seen.clear()
            self.smokes.append([t.x, t.y, 5.0])
        elif kind == "МИНА":
            self.mines.append([t.x - math.cos(t.angle) * t.r * 1.6, t.y - math.sin(t.angle) * t.r * 1.6, 1.0, t])
            del self.mines[:-12]
        else:
            for o in self.tanks:
                if o.alive and o.team == t.team and math.hypot(o.x - t.x, o.y - t.y) < 240:
                    o.hp = min(o.maxhp, o.hp + o.maxhp * 0.3)
                    self.burst(o.x, o.y, 14, (120, 230, 140), 110, 0.6)
        t.skill_cool = float(SKILLS[kind])
        self.sound("fix", self.volume_at(t.x, t.y))

    def update_skills(self, dt):
        for m in self.mines[:]:
            m[2] -= dt
            if m[2] > 0:
                continue
            for t in self.tanks:
                if t.alive and t.team != m[3].team and math.hypot(t.x - m[0], t.y - m[1]) < t.r + 14:
                    self.mines.remove(m)
                    self.explode(m[0], m[1], 80, m[3].dmg * 1.5, m[3])
                    break
        for s in self.strikes[:]:
            s[2] -= dt
            if s[2] <= 0:
                self.strikes.remove(s)
                self.explode(s[0], s[1], 80, s[3].dmg * 0.55, s[3])
        for s in self.smokes[:]:
            s[2] -= dt
            if s[2] <= 0:
                self.smokes.remove(s)

    def bot_buy(self, t):
        for key in sorted(perk_offer(t.perks), key=lambda k: -PERKS[k][1]):
            self.buy_perk(t, key)

    def kill(self, t, src):
        t.hp = 0
        t.queue = 0
        self.deaths += t is self.player
        src.kills += 1
        self.score[src.team] = self.score.get(src.team, 0) + 1
        self.wrecks.append((t.x, t.y, t.r))
        del self.wrecks[:-12]
        self.burst(t.x, t.y, 34, (255, 140, 40), 260, 0.8)
        self.burst(t.x, t.y, 20, (60, 60, 60), 120, 1.4)
        self.sound("boom", self.volume_at(t.x, t.y))
        who = "Вы уничтожили" if src.player else src.name + " уничтожил"
        self.say("%s: %s" % (who, "ваш танк" if t.player else t.name))
        if self.mode in ("team", "ffa"):
            t.respawn = 4.0
        elif self.mode == "revive":
            t.lives -= 1
            t.blood += 100  # за свою гибель
            if src is not t:
                src.blood += 100 + src.perk("bounty")  # за уничтожение
                if src.alive and src.perk("reaper"):
                    src.hp = src.maxhp
            if t.lives > 0:
                t.respawn = RESPAWN_WAIT
                if t.player:
                    self.offer, self.chosen = perk_offer(t.perks), set()
                else:
                    self.bot_buy(t)

    def explode(self, x, y, radius, dmg, src, skip=None):
        self.burst(x, y, 22, (255, 150, 50), radius * 2.6, 0.4)
        self.burst(x, y, 8, (80, 74, 66), radius, 0.8)
        self.sound("boom", self.volume_at(x, y) * 0.6)
        for t in self.tanks:
            if t is not skip and t.alive and t.team != src.team:
                d = math.hypot(t.x - x, t.y - y) - t.r
                if d < radius:
                    self.hurt(t, dmg * (1 - 0.55 * max(0, d) / radius), src, "взрыв")
        for r in range(int((y - radius) // TILE), int((y + radius) // TILE) + 1):
            for c in range(int((x - radius) // TILE), int((x + radius) // TILE) + 1):
                if 0 <= c < COLS and 0 <= r < ROWS and self.grid[r][c] == CRATE:
                    cx, cy = tile_center(c, r)
                    if math.hypot(cx - x, cy - y) < radius + 25:
                        self.hit_crate(c, r)

    def inside(self, t, s):
        """модули и танкисты на пути снаряда s внутри танка t"""
        speed = math.hypot(s[2], s[3]) or 1
        c, n = math.cos(t.angle), math.sin(t.angle)
        dx, dy = s[2] / speed, s[3] / speed
        way = (dx * c + dy * n, -dx * n + dy * c)
        px, py = (s[0] - t.x) / t.r, (s[1] - t.y) / t.r
        start = [px * c + py * n, -px * n + py * c]
        # точка входа — на краю танка, а не там, где снаряд оказался в этот кадр
        along = start[0] * way[0] + start[1] * way[1]
        off = max(0.0, 1.0 - (start[0] ** 2 + start[1] ** 2 - along ** 2))
        back = along + math.sqrt(off)
        return path_hits(t.layout, (start[0] - way[0] * back, start[1] - way[1] * back), way)

    def ignite(self, t, src):
        """попадание в двигатель может поджечь танк"""
        if not t.alive or t.spec is BOSS or t.burning > 0 or t.fireproof > 0 or random.random() >= FIRE_CHANCE:
            return
        t.burning, t.burn_tick, t.burn_by = FIRE_TIME, 1.0, src
        if t.player:
            self.say("Пожар!", 3.0)
        elif src.player:
            self.texts.append([t.x, t.y - 62, "Пожар!", (255, 150, 60), 1.4])

    def burn(self, t, dt):
        """огонь отнимает прочность раз в секунду, пока не потушат или не догорит"""
        t.ext_cool -= dt
        if t.burning <= 0:
            return
        t.burning -= dt
        t.burn_tick -= dt
        if random.random() < dt * 20:
            self.burst(t.x, t.y, 3, random.choice(((255, 120, 30), (255, 190, 60), (90, 80, 70))), 70, 0.7)
        if not t.player and t.ext_cool <= 0 and t.burning < FIRE_TIME - 4:  # боты тушат не сразу
            t.burning, t.ext_cool = 0.0, 30.0
            return
        if t.burn_tick > 0 or self.result is not None:
            return
        t.burn_tick += 1.0
        src = t.burn_by
        amount = min(int(t.maxhp * FIRE_DPS), int(math.ceil(t.hp)))
        t.hp -= amount
        src.dealt += amount
        if t.player:
            self.stats["taken"] += amount
        if t.player or src.player:
            self.texts.append([t.x, t.y - 40, "-%d %s" % (amount, "огонь"), (255, 140, 50), 1.0])
        if t.hp < 1:
            self.kill(t, src)

    FIXES = {"full": PARTS + CREWMEN, "rep": PARTS, "rep2": PARTS, "tracks": ("tracks",), "motor": ("engine", "tracks"),
             "gunkit": ("gun", "turret", "ammo"), "med": CREWMEN, "med2": CREWMEN, "salts": ("commander", "gunner")}

    def start_gear(self, save):
        """берёт с собой выбранное снаряжение; то, что действует весь бой, оплачивается сразу"""
        p = self.player
        self.gear, self.gear_spent = list(save["gear"]), 0
        self.gear_cool = {k: 0.0 for k in self.gear}
        self.boosts = {}  # сколько ещё действуют форсаж и адреналин
        for key in self.gear:
            if GEAR[key][3] or not self.pay(key):
                continue
            if key == "ration":
                p.speed, p.view = p.speed * 1.06, p.view * 1.06
                p.reload *= 0.94
            elif key == "fuel":
                p.speed *= 1.08
            elif key == "binoc":
                p.view *= 1.10
            elif key == "powder":
                p.dmg *= 1.05

    def pay(self, key):
        stock = self.save["stock"]
        if stock.get(key, 0) > 0:  # сначала расходуется купленный запас
            stock[key] -= 1
            return True
        price = GEAR[key][2]
        if self.save["silver"] < price:
            return False
        self.save["silver"] -= price
        self.gear_spent += price
        return True

    def gear_need_damage(self, key):
        """подсветить кнопку зелёным, когда есть что чинить"""
        return any(self.player.state[k] for k in self.FIXES.get(key, ()))

    def gear_need(self, key):
        """есть ли сейчас от предмета толк"""
        p = self.player
        if key in ("ext", "auto"):
            return p.burning > 0
        if key == "full":
            return self.gear_need_damage(key) or p.burning > 0
        if key in self.FIXES:
            return self.gear_need_damage(key)
        if key == "heal":
            return p.hp < p.maxhp
        return True

    def use_gear(self, key):
        p = self.player
        if not p.alive or self.result is not None or key not in self.gear_cool:
            return
        name, _, price, cool, _ = GEAR[key]
        if not cool or self.gear_cool[key] > 0:
            return
        if not self.gear_need(key):
            idle = {"rep": "Все модули целы", "rep2": "Все модули целы", "tracks": "Все модули целы",
                    "motor": "Все модули целы", "gunkit": "Все модули целы", "med": "Экипаж цел",
                    "med2": "Экипаж цел", "salts": "Экипаж цел", "ext": "Танк не горит", "auto": "Танк не горит"}
            self.say(idle.get(key, "Сейчас не нужно"), 1.2)
            return
        if not self.pay(key):
            self.say("Не хватает серебра", 1.5)
            return
        self.gear_cool[key] = float(cool)
        keys = self.FIXES.get(key, ())
        if key in ("rep", "med"):  # простые чинят только самое тяжёлое повреждение
            keys = (max(keys, key=lambda k: p.state[k]),)
        p.state.update(dict.fromkeys(keys, 0))
        if key in ("ext", "auto", "full", "foam"):
            p.burning = 0.0
        if key == "foam":
            p.fireproof = 15.0
        if key in ("boost", "turbo", "adren"):
            self.boosts[key] = 6.0 if key == "turbo" else 8.0
            self.apply_boosts()
            if key == "adren":
                p.cool *= 0.7
                p.guns = [g * 0.7 for g in p.guns]
        elif key == "heal":
            p.hp = min(p.maxhp, p.hp + p.maxhp * 0.25)
            self.burst(p.x, p.y, 14, (120, 230, 140), 110, 0.6)
        self.say(name + "!", 1.5)
        self.sound("fix")

    def apply_boosts(self):
        p = self.player
        p.fast = (1.35 if "boost" in self.boosts else 1.0) * (1.25 if "turbo" in self.boosts else 1.0)
        if "turbo" in self.boosts and "boost" not in self.boosts:
            p.fast = 1.6
        p.quick = 0.7 if "adren" in self.boosts else 1.0

    def update_gear(self, dt):
        self.player.fireproof -= dt
        for key in self.gear_cool:
            self.gear_cool[key] -= dt
        for key in list(self.boosts):
            self.boosts[key] -= dt
            if self.boosts[key] <= 0:
                del self.boosts[key]
                self.apply_boosts()
        if "auto" in self.gear_cool and self.player.burning > 0:
            self.use_gear("auto")

    def crit(self, t, zone, src, chance):
        """взрыв задевает случайный модуль или танкиста с этой стороны"""
        keys = list(ZONES[zone])
        self.damage_part(t, random.choices(keys, [ZONES[zone][k] for k in keys])[0], src, chance)

    def damage_part(self, t, key, src, chance):
        """повреждение модуля или ранение танкиста; True, если досталось"""
        if not t.alive or t.spec is BOSS or self.result is not None or random.random() > chance * (1 + src.perk("crit")):
            return False
        old = t.state[key]
        worst = 2 if key in PARTS else 1  # танкиста можно только ранить
        if old >= worst:
            return False
        # боеукладка сначала только повреждается; сломать её можно вторым попаданием
        new = min(worst, old + (1 if key == "ammo" or random.random() > 0.25 else 2))
        t.state[key] = new
        t.fix_in[key] = (10.0 if key in PARTS else 15.0) if new == 2 else 20.0
        text = BROKEN_TEXT[key] if new == 2 else HURT_TEXT[key]
        if t.player:
            self.say(text, 2.2)
        elif src.player:
            self.texts.append([t.x, t.y - 62, text, (255, 200, 90), 1.4])
        if key == "ammo" and new == 2:
            if self.last_stand(t):
                t.state[key] = 1
                t.hp = 1
                return True
            self.burst(t.x, t.y, 40, (255, 200, 60), 340, 0.9)
            left = int(math.ceil(t.hp))
            t.hp = 0
            src.dealt += left
            if t.player:
                self.stats["taken"] += left
            self.kill(t, src)
            self.say("%s: %s" % ("Ваш танк" if t.player else t.name, BROKEN_TEXT["ammo"]))
        return True

    def heal(self, t, dt):
        """экипажи чинят сломанное сами, но только до жёлтого; боты со временем долечивают всё"""
        for key, level in t.state.items():
            if level and (level == 2 or not t.player):
                t.fix_in[key] -= dt * (1 + t.perk("mechanic"))
                if t.fix_in[key] <= 0:
                    t.state[key] = level - 1
                    t.fix_in[key] = 20.0

    def bounce(self, s, t, src, dmg, text, sound):
        """снаряд не причинил урона: рикошет или непробитие"""
        self.texts.append([t.x, t.y - 40, text, (230, 230, 230), 1.0])
        self.burst(s[0], s[1], 6, (255, 240, 180), 260, 0.25)
        self.sound(sound, self.volume_at(t.x, t.y))
        if t.player:
            self.ricochets += sound == "rico"
            self.stats["blocked"] += int(dmg)
        if src.player:
            self.stats["hits"] += 1

    def verdict(self, src, t, came, ammo):
        """цвет светофора для выстрела src по t с направления came"""
        side, angle = facet(angdiff(came, t.angle))
        if src.spec["kind"] == "a" and ammo != 1:  # огромный снаряд арты пробивает всегда
            return 2
        return judge(gun_pen(src.spec, ammo, getattr(src, "pen_tier", None)), t.mm[side], angle)

    def shell_hit(self, s, t):
        src, kind, dmg, splash = s[4], s[6], s[7], s[8]
        came = math.atan2(-s[3], -s[2])
        side = facet(angdiff(came, t.angle))[0]
        zone, label = (("front", "в лоб"), ("side", "в борт"), ("rear", "в корму!"))[side]
        light = self.verdict(src, t, came, kind)
        dmg *= 1 - t.perk("front" if zone == "front" else "flank")
        pierced = light == 2 or (light == 1 and random.random() < 0.5)
        if not pierced:
            if kind != 2:
                self.bounce(s, t, src, dmg, "Не пробил!", "nopen")
                if "tracks" in self.inside(t, s):
                    self.damage_part(t, "tracks", src, 0.25)
                return
            dmg *= HE_LEFT  # фугас бьёт и без пробития, но слабо
        self.burst(s[0], s[1], 10, (255, 170, 70), 200, 0.35)
        self.sound("pen", self.volume_at(t.x, t.y))
        if src.player:
            self.stats["hits"] += 1
            self.stats["pens"] += pierced
        roll = 1.2 if random.random() < src.perk("fortune") else random.uniform(0.88, 1.12)
        self.hurt(t, dmg * roll, src, label)
        if pierced:
            path = self.inside(t, s)
            if "engine" in path:
                self.ignite(t, src)
            for key in path:  # фугас чаще ломает модули
                if self.damage_part(t, key, src, 0.65 if kind == 2 else 0.5):
                    break
        if splash:
            self.explode(s[0], s[1], splash, s[7] * (0.6 if kind == 2 else 0.45), src, skip=t)

    def update_shells(self, dt):
        keep = []
        for s in self.shells:
            s[5] -= dt
            dead = s[5] <= 0
            # мелкими шагами, чтобы быстрый снаряд не проскочил сквозь танк или стену
            steps = int(math.hypot(s[2], s[3]) * dt / 14) + 1
            for _ in range(steps):
                if dead:
                    break
                s[0] += s[2] * dt / steps
                s[1] += s[3] * dt / steps
                tile = self.tile_at(s[0], s[1])
                if tile in WALLS:
                    dead = True
                    self.burst(s[0], s[1], 6, (200, 190, 170), 140, 0.3)
                    if tile == CRATE:
                        self.hit_crate(int(s[0] // TILE), int(s[1] // TILE))
                    if s[8]:
                        self.explode(s[0] - s[2] * 0.009, s[1] - s[3] * 0.009, s[8], s[7] * 0.6, s[4])
                    break
                for t in self.tanks:
                    if abs(t.x - s[0]) < t.r and abs(t.y - s[1]) < t.r and t is not s[4] \
                            and math.hypot(t.x - s[0], t.y - s[1]) < t.r:
                        if t.alive and t.team != s[4].team:
                            self.shell_hit(s, t)
                            dead = True
                            break
            if not dead:
                keep.append(s)
            elif s[5] <= 0 and s[8]:  # на излёте фугас тоже взрывается
                self.explode(s[0], s[1], s[8], s[7] * 0.6, s[4])
        self.shells = keep

    def hit_crate(self, c, r):
        if self.grid[r][c] != CRATE:
            return
        self.crate_hp[(c, r)] = self.crate_hp.get((c, r), 2) - 1
        if self.crate_hp[(c, r)] <= 0:
            self.break_tile(c, r)

    def break_tile(self, c, r):
        self.rec["breaks"].append([len(self.rec["frames"]), c, r])
        self.grid[r][c] = EMPTY
        img = self.chunks.get((c // CHUNK, r // CHUNK))
        if img is not None:
            draw_tile(img, self.grid, c, r, self.theme, c // CHUNK * CHUNK_PX, r // CHUNK * CHUNK_PX)
        self.small_chunks.pop((c // CHUNK, r // CHUNK), None)
        self.mini_cell(c, r)
        self.burst(*tile_center(c, r), 14, (164, 120, 70), 170, 0.6)

    # -- ремкомплект, аптечка, снаряды
    def next_ammo(self):
        for i in (1, 2, 3):
            n = (self.ammo + i) % 3
            if self.stock[n] > 0:
                self.ammo = n
                return

    # -- движение и боты
    def move(self, t, dx, dy, dt):
        """dx, dy: желаемое направление длиной 0..1. Разгон и поворот с инерцией."""
        power = min(1.0, math.hypot(dx, dy))
        t.driving = power > 0.1
        drive, steer = t.mobility()
        ice = self.tile_at(t.x, t.y) == ICE
        target_v = want_w = 0.0
        if power > 0.1:
            want = math.atan2(dy, dx)
            diff = angdiff(want, t.angle)
            # запас, чтобы не дёргалось; игроку задний ход включается охотнее
            t.back = abs(diff) > ((1.7, 2.15) if t.player else (1.9, 2.5))[0 if t.back else 1]
            if t.back:
                diff = angdiff(want + math.pi, t.angle)
            want_w = clamp(diff * 5, -t.turn, t.turn) * steer
            if t.spec.get("wheeled"):  # на колёсах поворот зависит от скорости
                want_w *= 0.45 + 0.55 * min(1.0, abs(t.v) / (t.speed * 0.3))
            align = max(0.0, math.cos(diff))
            target_v = t.speed * drive * power * align * (-0.6 if t.back else 1.0)
        t.w += (want_w - t.w) * (1 - math.exp(-dt * 11))
        turned = t.w * dt
        t.angle += turned
        if t.fixed or not t.player or t.state["turret"] == 2:  # орудие уезжает вместе с корпусом
            t.turret += turned
        t.v += (target_v - t.v) * (1 - math.exp(-dt * (1.2 if ice else 4.5)))
        t.x += math.cos(t.angle) * t.v * dt
        t.y += math.sin(t.angle) * t.v * dt
        self.collide(t)

    def aim_turret(self, t, goal, speed, dt):
        speed *= t.traverse()
        if t.fixed:
            rel = angdiff(goal, t.angle)
            if not t.driving and abs(rel) > GUN_ARC * 0.6:  # стоящая ПТ-САУ доворачивает корпус
                turn = math.copysign(min(t.turn * t.mobility()[1] * dt, abs(rel) - GUN_ARC * 0.6), rel)
                t.angle += turn
                t.turret += turn
            goal = t.angle + clamp(angdiff(goal, t.angle), -GUN_ARC, GUN_ARC)
        diff = angdiff(goal, t.turret)
        step = min(speed * dt, abs(diff) * (1 - math.exp(-dt * 14)))
        t.turret += math.copysign(step, diff)

    def clear_way(self, ax, ay, bx, by, radius):
        dx, dy = bx - ax, by - ay
        d = math.hypot(dx, dy) or 1
        px, py = -dy / d * radius, dx / d * radius
        steps = int(d / 24) + 1
        for i in range(1, steps + 1):
            x, y = ax + dx * i / steps, ay + dy * i / steps
            if self.tile_at(x + px, y + py) in SOLID or self.tile_at(x - px, y - py) in SOLID:
                return False
        return True

    def smooth_path(self, t, path):
        """убирает лишние точки, чтобы боты ехали по прямой, а не зигзагом по клеткам"""
        out, x, y, i = [], t.x, t.y, 0
        while i < len(path):
            j = i
            while j + 1 < len(path) and j - i < 8 and self.clear_way(x, y, *path[j + 1], t.r * 0.9):
                j += 1
            out.append(path[j])
            x, y = path[j]
            i = j + 1
        return out

    def collide(self, t):
        r, grid = t.r, self.grid
        for cy in range(int((t.y - r) // TILE), int((t.y + r) // TILE) + 1):
            for cx in range(int((t.x - r) // TILE), int((t.x + r) // TILE) + 1):
                if 0 <= cx < COLS and 0 <= cy < ROWS and grid[cy][cx] in SOLID:
                    px = clamp(t.x, cx * TILE, cx * TILE + TILE)
                    py = clamp(t.y, cy * TILE, cy * TILE + TILE)
                    d = math.hypot(t.x - px, t.y - py)
                    if d < r:
                        if t.spec is BOSS and grid[cy][cx] != WATER and 0 < cx < COLS - 1 and 0 < cy < ROWS - 1:
                            self.break_tile(cx, cy)
                        elif d > 0:
                            t.x += (t.x - px) / d * (r - d)
                            t.y += (t.y - py) / d * (r - d)
        for o in self.tanks:
            if o is t or not o.alive:
                continue
            gap = r + o.r
            dx, dy = t.x - o.x, t.y - o.y
            if -gap < dx < gap and -gap < dy < gap:
                d = math.hypot(dx, dy)
                if 0 < d < gap:
                    if o.team != t.team:
                        self.ram(t, o, -dx / d, -dy / d)
                    t.x += dx / d * (gap - d) * 0.5
                    t.y += dy / d * (gap - d) * 0.5
        t.x = clamp(t.x, TILE + r, WW - TILE - r)
        t.y = clamp(t.y, TILE + r, WH - TILE - r)

    def ram(self, a, b, nx, ny):
        """таран: урон зависит от скорости сближения и массы, тяжёлому достаётся меньше"""
        closing = (math.cos(a.angle) * a.v - math.cos(b.angle) * b.v) * nx \
            + (math.sin(a.angle) * a.v - math.sin(b.angle) * b.v) * ny
        if closing < 70 or self.intro > 0 or a.rammed.get(b, 1e9) - self.time < 1.0:
            return
        a.rammed[b] = b.rammed[a] = self.time
        ma, mb = (t.r ** 2 * {"l": 0.7, "m": 1.0, "h": 1.5, "t": 1.1, "a": 0.8}[t.spec["kind"]]
                  * (0.7 if t.spec.get("wheeled") else 1.0) for t in (a, b))
        force = closing / 180 * 0.1 * min(a.maxhp, b.maxhp) * 2 / (ma + mb)
        self.burst((a.x + b.x) / 2, (a.y + b.y) / 2, 14, (255, 200, 110), 220, 0.35)
        self.sound("pen", self.volume_at(a.x, a.y))
        a.v *= 0.3
        b.v *= 0.3
        self.hurt(b, force * ma, a, "таран")
        self.hurt(a, force * mb, b, "таран")

    # дорожки на карте для команды 0 (в клетках); команде 1 они достаются зеркально
    LANES = (((11, 30), (16, 12), (40, 9), (66, 11)),
             ((26, 40), (36, 34), (44, 30), (60, 20)),
             ((36, 50), (58, 49), (74, 40), (76, 20)))

    def lane_point(self, t):
        c, r = self.LANES[t.lane][t.wp]
        if t.team == 1:
            c, r = COLS - 1 - c, ROWS - 1 - r
        return tile_center(c, r)

    def open_spot(self, x, y, spread):
        """свободная клетка около точки, чтобы боты не целились в одну и ту же"""
        for _ in range(8):
            gx = clamp(x + random.uniform(-spread, spread), TILE * 2, WW - TILE * 2)
            gy = clamp(y + random.uniform(-spread, spread), TILE * 2, WH - TILE * 2)
            if self.tile_at(gx, gy) not in SOLID:
                return gx, gy
        return x, y

    def cover_spot(self, t, enemy):
        """ближайшее место, где стена закрывает от врага"""
        for radius in (2, 3, 4):
            spots = [(t.x + math.cos(a) * radius * TILE, t.y + math.sin(a) * radius * TILE)
                     for a in (i * math.tau / 12 for i in range(12))]
            random.shuffle(spots)
            for x, y in spots:
                if self.tile_at(x, y) not in SOLID and not self.sight(Spot(x, y), enemy)[0]:
                    return x, y
        return None

    def pick_target(self, t, foes):
        seen = [e for e in foes if math.hypot(e.x - t.x, e.y - t.y) < 700 and self.los(t, e)]
        if not seen:
            return None

        def score(e):  # ближний, подбитый и уже выбранный интереснее
            extra = 0
            if self.mode in ("waves", "boss"):  # цели разбирают между собой, а не все на одну
                extra = 170 * sum(1 for o in self.tanks if o is not t and o.alive and o.team == t.team
                                  and o.target is e)
                if e.player:
                    extra += 130
            return math.hypot(e.x - t.x, e.y - t.y) + e.hp / e.maxhp * 250 - (140 if e is t.target else 0) + extra
        return min(seen, key=score)

    def choose_goal(self, t):
        if t.shelled > 0:  # арта пристрелялась: отъезжаем в сторону
            t.goal = self.open_spot(t.x, t.y, 420)
            return
        foes = [e for e in self.tanks if e.team != t.team and e.alive and self.sees(t.team, e)]
        target = self.pick_target(t, foes)
        if target and target is not t.target:
            t.react = random.uniform(0.35, 0.9) * (1.6 - t.mind)  # человек не стреляет мгновенно
        t.target = target
        t.cover = None
        kind = t.spec["kind"]
        if target:
            t.goal = (target.x, target.y)
            retreat, hide, _ = TEMPERS[t.temper]
            if t.cool > hide or t.hp < t.maxhp * retreat:
                t.cover = self.cover_spot(t, target)
                if t.cover:
                    t.goal = t.cover
            return
        if self.mode == "ffa":
            if not t.goal or math.hypot(t.goal[0] - t.x, t.goal[1] - t.y) < 150:
                t.goal = self.open_spot(CENTER[0] + random.uniform(-1900, 1900),
                                        CENTER[1] + random.uniform(-1300, 1300), 100)
            return
        if self.mode in ("waves", "boss"):
            enemies = [e for e in self.tanks if e.team != t.team and e.alive]
            if enemies:  # каждый выбирает своего противника и не ходит за игроком хвостом
                def far(e):
                    mates = sum(1 for o in self.tanks
                                if o is not t and o.alive and o.team == t.team and o.prey is e)
                    return math.hypot(e.x - t.x, e.y - t.y) + 700 * mates + (500 if e.player else 0)
                e = t.prey = min(enemies, key=far)
                side = (self.tanks.index(t) % 3 - 1) * 0.9  # подходят с разных сторон
                a = math.atan2(t.y - e.y, t.x - e.x) + side
                t.goal = self.open_spot(e.x + math.cos(a) * 260, e.y + math.sin(a) * 260, 140)
            return
        if kind == "a":  # арта держится в тылу
            if not t.goal or math.hypot(t.goal[0] - t.x, t.goal[1] - t.y) < 120:
                t.goal = self.open_spot(t.home[0], t.home[1], 240)
            return
        if t.lane is None:
            mates = sum(1 for o in self.tanks if o.team == t.team and o is not t and o.lane is not None)
            t.lane = (mates + (1 if t.team else 0)) % 3
        elapsed = self.full_time - self.time
        push = elapsed > (100 if self.mode == "capture" else 150) and t.lane == 1
        if self.mode == "capture" and (push or elapsed > 210 or self.capture[1 - t.team] > 25):
            t.goal = self.open_spot(CENTER[0], CENTER[1], ZONE_R * 0.8)
            return
        if self.mode in ("revive", "team") and elapsed > 180:  # бой затянулся: ищем оставшихся
            enemies = [e for e in self.tanks if e.team != t.team and e.alive]
            if enemies:
                e = min(enemies, key=lambda e: math.hypot(e.x - t.x, e.y - t.y))
                t.goal = self.open_spot(e.x, e.y, 260)
                return
        # свои заметили врага неподалёку: заходим к нему сбоку, каждый со своей стороны
        near = [e for e in foes if math.hypot(e.x - t.x, e.y - t.y) < (1500 if elapsed < 120 else 3000)]
        if near and kind != "t" and random.random() < 0.65:
            e = min(near, key=lambda e: math.hypot(e.x - t.x, e.y - t.y))
            a = math.atan2(t.y - e.y, t.x - e.x) + (t.lane - 1) * 0.9
            gap = 420 if kind == "l" else 260
            t.goal = self.open_spot(e.x + math.cos(a) * gap, e.y + math.sin(a) * gap, 90)
            return
        arrived = math.hypot(self.lane_point(t)[0] - t.x, self.lane_point(t)[1] - t.y) < 260
        if arrived:
            t.hold -= 1
            limit = 1 if kind == "t" and elapsed < 150 else 3  # ПТ-САУ держат позицию
            if t.hold <= 0 and t.wp < limit:
                t.wp += 1
                t.hold = random.randint(0, 2 if kind == "l" else 6)
        if not arrived or not t.goal or math.hypot(t.goal[0] - t.x, t.goal[1] - t.y) < 100:
            x, y = self.lane_point(t)
            t.goal = self.open_spot(x, y, 220)

    def arty_bot(self, t, dt):
        reach = t.spec["range"]
        foes = [e for e in self.tanks if e.team != t.team and e.alive and self.sees(t.team, e)
                and math.hypot(e.x - t.x, e.y - t.y) <= reach]
        # вражеские выстрелы, замеченные по трассеру (не мгновенно)
        traces = [tr for tr in self.traced if tr[3].team != t.team and tr[3].alive and tr[2] < 8.0
                  and math.hypot(tr[0] - t.x, tr[1] - t.y) <= reach]
        if t.cool > 0 or not (foes or traces):
            return
        t.react -= dt
        if t.react > 0:
            return
        close = [e for e in foes if math.hypot(e.x - t.x, e.y - t.y) < 430 and self.los(t, e)]
        if close:  # враг рядом: бьём прямой наводкой
            e = close[0]
            if self.turn_gun(t, e.x, e.y, dt) < 0.1:
                self.fire(t)
            return
        tr = traces[0] if traces and (not foes or random.random() < 0.6) else None
        e = None if tr else min(foes, key=lambda e: e.hp / e.maxhp * 600 + abs(e.v) * 3 + random.uniform(0, 500))
        x, y = (tr[0], tr[1]) if tr else (e.x, e.y)
        if not t.driving and self.turn_gun(t, x, y, dt) > 0.15:
            return  # сначала навести орудие
        if tr:
            self.traced.remove(tr)
        else:
            lead = (1.3 + math.hypot(e.x - t.x, e.y - t.y) / 1800) * random.uniform(0.2, 0.9)
            x, y = x + math.cos(e.angle) * e.v * lead, y + math.sin(e.angle) * e.v * lead
        self.fire_arty(t, x + random.gauss(0, 60), y + random.gauss(0, 60))
        t.react = random.uniform(1.0, 3.0)

    def bot(self, t, dt):
        t.think -= dt
        if t.think <= 0 and self.path_budget > 0:
            self.path_budget -= 1
            t.think = random.uniform(0.9, 1.5)
            self.choose_goal(t)
            if t.goal:
                here = (int(t.x // TILE), int(t.y // TILE))
                t.path = self.smooth_path(t, astar(self.grid, here,
                                                   (int(t.goal[0] // TILE), int(t.goal[1] // TILE))))
            t.stuck += 1
            if t.stuck >= 2:
                if math.hypot(t.x - t.last[0], t.y - t.last[1]) < 25 and not t.target and t.spec["kind"] != "a":
                    t.reverse = 0.7
                t.stuck, t.last = 0, (t.x, t.y)
            if random.random() < 0.4:
                t.strafe = -t.strafe

        arty = t.spec["kind"] == "a"
        e = t.target if t.target and t.target.alive and not arty else None
        dist = math.hypot(e.x - t.x, e.y - t.y) if e else 0
        dx = dy = 0.0
        follow = True
        if t.reverse > 0:
            t.reverse -= dt
            a = t.angle + math.pi + 0.5
            dx, dy, follow = math.cos(a), math.sin(a), False
        elif e and not t.cover and self.los(t, e):
            retreat, _, bold = TEMPERS[t.temper]
            keep = {"h": 270, "m": 340, "l": 430, "t": 520}[t.spec["kind"]] * bold
            ux, uy = (e.x - t.x) / (dist or 1), (e.y - t.y) / (dist or 1)
            follow = dist > keep + 90 and not t.fixed
            if t.hp < t.maxhp * retreat and t.spec is not BOSS:
                dx, dy, follow = -ux, -uy, False
            elif t.fixed:
                follow = dist > 620
            elif dist < keep - 130 and t.spec is not BOSS:
                dx, dy = -ux * 0.7, -uy * 0.7
            elif not follow and t.spec is not BOSS:  # не стоим столбом: чуть смещаемся вбок
                dx, dy = -uy * t.strafe * 0.45, ux * t.strafe * 0.45
                if t.mind > 0.45:  # выкатился, выстрелил, откатился на перезарядку
                    step = -0.45 if t.cool > 0.8 else 0.3
                    dx, dy = dx * 0.6 + ux * step, dy * 0.6 + uy * step
        if follow and t.path:
            px, py = t.path[0]
            d = math.hypot(px - t.x, py - t.y)
            if d < 28:
                t.path.pop(0)
            elif d > 0:
                dx, dy = (px - t.x) / d, (py - t.y) / d
        if t.shelled > 0:
            t.shelled -= dt
        if not e and not arty and t.spec is not BOSS:  # без врага перед глазами иногда осматривается
            if t.pause <= 0 and t.temper != "rush" and random.random() < dt * 0.08:
                t.pause = random.uniform(0.5, 1.8)
            if t.pause > 0:
                t.pause -= dt
                dx = dy = 0.0
        if (dx or dy) and t.spec is not BOSS:  # не жмёмся друг к другу
            for o in self.tanks:
                if o is not t and o.alive and o.team == t.team:
                    d = math.hypot(t.x - o.x, t.y - o.y)
                    if 0 < d < 150:
                        dx += (t.x - o.x) / d * (150 - d) / 110
                        dy += (t.y - o.y) / d * (150 - d) / 110
        self.move(t, dx, dy, dt)

        if arty:
            self.arty_bot(t, dt)
        elif e:
            t.react -= dt
            t.memory = [e.x, e.y, 7.0]
            t.error *= math.exp(-dt * t.mind)  # чем дольше целится, тем точнее
            lead = dist / (900 * (1 + t.perk('shellspeed'))) * t.lead_k
            want = math.atan2(e.y + math.sin(e.angle) * e.v * lead - t.y,
                              e.x + math.cos(e.angle) * e.v * lead - t.x)
            spread = (self.diff[1] if t.team else 0.09) * (1 + min(1.0, abs(e.v) / 200) * 0.6) * (1.6 - t.mind)
            self.aim_turret(t, want + t.error, t.tturn, dt)
            if t.react <= 0 and t.cool <= 0 and abs(angdiff(want + t.error, t.turret)) < 0.06 and self.los(t, e):
                self.fire(t)
                t.error = random.uniform(-spread, spread)
                t.lead_k = random.uniform(0.5 + 0.5 * t.mind, 1.5 - 0.5 * t.mind)  # с упреждением ошибаются
        else:
            self.look_around(t, dt)

    def look_around(self, t, dt):
        """без цели башня смотрит туда, откуда стреляли или где видели врага, иначе оглядывается"""
        for name in ("alarm", "memory"):
            spot = getattr(t, name)
            if spot:
                spot[2] -= dt
                if spot[2] <= 0:
                    setattr(t, name, None)
        spot = t.alarm or t.memory
        if spot:
            self.aim_turret(t, math.atan2(spot[1] - t.y, spot[0] - t.x), t.tturn * (0.4 + 0.5 * t.mind), dt)
        else:
            t.scan += dt
            self.aim_turret(t, t.angle + math.sin(t.scan * 0.9 + t.mind * 9) * 0.9, t.tturn * 0.4, dt)

    def sight(self, a, b):
        """(нет ли стены между танками, есть ли кусты на линии или под целью)"""
        dx, dy = b.x - a.x, b.y - a.y
        steps = int(math.hypot(dx, dy) / 22) + 1
        grid, bush = self.grid, False
        for i in range(1, steps + 1):
            c, r = int((a.x + dx * i / steps) // TILE), int((a.y + dy * i / steps) // TILE)
            if 0 <= c < COLS and 0 <= r < ROWS:
                if grid[r][c] in WALLS:
                    return False, bush
                if grid[r][c] == BUSH and i * 22 > 70:  # кусты вплотную к наблюдателю не мешают ему
                    bush = True
        return True, bush

    def update_visibility(self):
        """засвет как в танковых боях: обзор против маскировки, 50 м вплотную, цель видна ещё 5 секунд"""
        living = [t for t in self.tanks if t.alive]
        for o in living:
            if o.buff["smoke"] > 0:
                continue
            moving = abs(o.v) > 15
            for t in living:
                if t.team == o.team:
                    continue
                d = math.hypot(o.x - t.x, o.y - t.y)
                view = t.sight_range()
                if d >= min(view, 800):
                    continue
                if d >= 125:
                    clear, bush = self.sight(t, o)
                    if not clear:
                        continue
                    camo = (o.camo_move if moving else o.camo) + o.perk("camo")
                    if o.fired > 0:
                        camo *= 0.3
                    if bush:
                        camo += 0.12 if o.fired > 0 else 0.38
                    if d >= view * (1 - min(0.75, camo)):
                        continue
                if t.player:
                    if o.seen.get(0, 0) <= 0:
                        self.stats["spotted"] += 1
                    o.by_player = 5.0
                o.seen[t.team] = 0.4 if "ghost" in o.perks else 5.0
            if self.mode == "boss" and o.spec is BOSS:
                o.seen[0] = 2.0

    def next_wave(self):
        self.wave += 1
        for t in self.tanks[1:]:
            if t.team == 0 and not t.alive:
                t.spawn(t.home)
            elif t.team == 0:
                t.hp = min(t.maxhp, t.hp + t.maxhp * 0.5)
                t.state = dict.fromkeys(t.state, 0)
                t.burning = 0.0
        self.tanks = [t for t in self.tanks if t.team == 0]
        count = min(6, 1 + (self.wave + 1) // 2 + (self.wave > 5))
        tier = max(1, self.tier - (self.wave < 4))
        spots = SPAWN_B + [SPAWN_FFA[1], SPAWN_FFA[4]]
        for i in range(count):
            bot = self.add_bot(1, spots[i], self.foe_color, self.match_class(tier))
            bot.maxhp = bot.hp = int(bot.maxhp * (0.4 + 0.05 * self.wave))
            bot.dmg *= 0.75
        self.stock[0] += 10
        self.stock[2] += 5
        self.say("Волна %d из 8" % self.wave, 3)

    def check_end(self, dt):
        p = self.player
        alive = [0, 0]
        for t in self.tanks:
            if t.alive and t.team < 2:
                alive[t.team] += 1
        mode = self.mode
        if mode == "capture":
            inside = [0, 0]
            for t in self.tanks:
                if t.alive and math.hypot(t.x - CENTER[0], t.y - CENTER[1]) < ZONE_R:
                    inside[t.team] += 1
            for team in (0, 1):
                if inside[team] and not inside[1 - team]:
                    self.capture[team] = min(100, self.capture[team] + 0.9 * min(3, inside[team]) * dt)
                elif not inside[team]:
                    self.capture[team] = max(0, self.capture[team] - 5 * dt)
            if not alive[0] and not alive[1]:
                self.finish("draw", "Все танки уничтожены")
            elif not alive[1]:
                self.finish("win", "Все враги уничтожены")
            elif not alive[0]:
                self.finish("loss", "Ваша команда уничтожена")
            elif self.capture[0] >= 100:
                self.finish("win", "Центр захвачен")
            elif self.capture[1] >= 100:
                self.finish("loss", "Враг захватил центр")
            elif self.time <= 0:
                hp = [sum(t.hp / t.maxhp for t in self.tanks if t.team == team) for team in (0, 1)]
                result = "draw" if abs(hp[0] - hp[1]) < 0.25 else "win" if hp[0] > hp[1] else "loss"
                self.finish(result, "Время вышло")
        elif mode == "revive":
            left = [sum(t.lives for t in self.tanks if t.team == team) for team in (0, 1)]
            if not left[0] or not left[1] or self.time <= 0:
                if left[0] == left[1]:
                    self.finish("draw", "Жизней осталось поровну: %d" % left[0])
                else:
                    self.finish("win" if left[0] > left[1] else "loss", "Жизней осталось: %d против %d" % tuple(left))
        elif mode == "team":
            a, b = self.score.get(0, 0), self.score.get(1, 0)
            if a >= 12 or b >= 12 or self.time <= 0:
                self.finish("draw" if a == b else "win" if a > b else "loss", "Счёт %d : %d" % (a, b))
        elif mode == "ffa":
            mine = self.score.get(0, 0)
            best = max([v for k, v in self.score.items() if k] or [0])
            if mine >= 6 or best >= 6 or self.time <= 0:
                self.finish("draw" if mine == best else "win" if mine > best else "loss",
                            "Ваши победы: %d, у соперника: %d" % (mine, best))
        elif mode == "waves":
            if not p.alive:
                self.finish("loss", "Вы продержались до волны %d" % self.wave)
            elif not alive[1]:
                if self.wave >= 8:
                    self.finish("win", "Все 8 волн отбиты")
                else:
                    self.wave_wait -= dt
                    if self.wave_wait <= 0:
                        self.wave_wait = 3.0
                        self.next_wave()
        else:
            if not self.boss.alive:
                self.finish("win", "Колосс повержен")
            elif not alive[0]:
                self.finish("loss", "Отряд уничтожен")
            elif self.time <= 0:
                self.finish("loss", "Колосс выстоял")

    def finish(self, result, reason):
        if self.result is not None:
            return
        self.result, self.reason = result, reason
        win = result == "win"
        p, save = self.player, self.save
        boost = 1.5 if win else 1.0
        xp = 80 + p.dealt / DMG_SCALE * 0.25 + p.kills * 60
        silver = 300 + p.dealt / DMG_SCALE * 0.4 + p.kills * 150 + (400 if win else 0)
        if self.mode == "waves":
            xp += self.wave * 45
            silver += self.wave * 120
            save["best_wave"] = max(save["best_wave"], self.wave)
        if self.mode == "boss" and win:
            xp += 300
            silver += 800
            save["boss_kills"] += 1
        today = str(datetime.date.today())
        self.daily = win and save["daily"].get(self.tid) != today
        if self.daily:  # первая победа дня на этом танке
            save["daily"][self.tid] = today
            boost *= 2
        self.got_gold = (WIN_GOLD if win else 0) + (5 if self.daily else 0)
        save["gold"] += self.got_gold
        self.got_tokens = (6 if win else 3) + min(5, p.kills)  # жетоны: вторая валюта магазина
        save["tokens"] += self.got_tokens
        for field, times in (("triple_xp", 3), ("double_xp", 2)):  # купленные усилители опыта не складываются
            if save.get(field, 0) > 0:
                save[field] -= 1
                boost *= times
                break
        xp = int(xp * boost)
        silver = int(silver * (1 + 0.2 * (self.tier - 1)))
        bonus = CAT_BONUS[p.spec["cat"]]
        silver = int(silver * bonus)
        self.got_xp, self.got_silver, self.got_free = xp, silver, int(xp * bonus / 3)
        if save["boost_silver"] > 0:
            save["boost_silver"] -= 1
            self.got_silver = silver = silver * 2
        if save["boost_free"] > 0:
            save["boost_free"] -= 1
            self.got_free *= 2
        self.update_marks()
        save["silver"] += silver
        save["tank_xp"][self.tid] = save["tank_xp"].get(self.tid, 0) + xp
        save["free_xp"] += self.got_free
        save["xp"] += xp
        self.new_quests, self.new_levels = add_progress(save, dict(
            battles=1, wins=win, damage=p.dealt, kills=p.kills, spotted=self.stats["spotted"],
            hits=self.stats["hits"], pens=self.stats["pens"], blocked=self.stats["blocked"], xp=xp))
        row = save["tstats"].get(self.tid, [0, 0, 0, 0])
        save["tstats"][self.tid] = [row[0] + 1, row[1] + int(win), row[2] + p.kills, row[3] + self.deaths]
        save["battles"] += 1
        save["damage"] += p.dealt
        save["spotted"] += self.stats["spotted"]
        save["wins"] += int(win)
        save["kills"] += p.kills
        save["ricochets"] += self.ricochets
        if self.mode in NORMAL_MODES:  # без «Возрождения», выживания и босса
            save["best_dmg"] = max(save["best_dmg"], p.dealt)
            save["best_kills"] = max(save["best_kills"], p.kills)
            st = save["st"]
            for key, value in (("battles", 1), ("damage", p.dealt), ("xp", self.got_xp),
                               ("shots", self.stats["shots"]), ("hits", self.stats["hits"])):
                st[key] = st.get(key, 0) + value
        for key, title, _, coins, test in AWARDS:
            if key not in save["awards"] and test(save):
                save["awards"].append(key)
                save["silver"] += coins * 4
                save["gold"] += coins // 10
                self.new_awards.append("%s: +%d серебра и %d золота" % (title, coins * 4, coins // 10))
        store_save(save)
        self.keep_replay()
        self.sound("win" if win else "lose")

    def update_marks(self):
        need = mark_damage(self.tier, self.mode)
        if not need:
            return
        save, tid = self.save, self.tid
        old = save["moe"].get(tid, 0.0)
        total = self.player.dealt + self.stats["assist"]
        new = old + (min(100.0, 100.0 * total / need) - old) * 0.12
        save["moe"][tid] = new
        had = save["marks"].get(tid, 0)
        save["marks"][tid] = max(had, sum(new >= level for level in MARK_LEVELS))
        self.moe_info = (old, new, int(need * old / 100), had, save["marks"][tid])

    def update(self, dt, move, aim):
        for q in self.parts:
            q[0] += q[2] * dt
            q[1] += q[3] * dt
            q[2] *= 0.93
            q[3] *= 0.93
            q[4] -= dt
        self.parts = [q for q in self.parts if q[4] > 0]
        for txt in self.texts:
            txt[1] -= 30 * dt
            txt[4] -= dt
        self.texts = [t for t in self.texts if t[4] > 0][-10:]
        self.shake = max(0, self.shake - dt)
        self.msg_time -= dt
        if self.result is not None:
            return
        self.time -= dt
        self.rec_clock += dt
        if self.rec_clock >= REPLAY_STEP:
            self.record()
        self.update_gear(dt)
        p = self.player
        for t in self.tanks:
            t.cool -= dt
            if t.spec.get("double"):
                t.guns = [g - dt for g in t.guns]
                t.gap -= dt
                t.cool = t.gun_wait()
            if t.drum and t.cool < -t.reload:  # давно не стреляли: барабан дозаряжен
                t.loaded = t.drum
            t.fired -= dt
            t.protect -= dt
            t.blast_cool -= dt
            if t.alive:
                self.heal(t, dt)
                self.burn(t, dt)
                if t.perks and t.hp < t.maxhp:
                    t.hp = min(t.maxhp, t.hp + t.maxhp * t.perk("regen") * dt)
            if self.mode == "revive":
                t.skill_cool -= dt
                if not t.player and t.alive and t.target and t.skill_cool <= 0 and random.random() < dt * 0.5 \
                        and (t.skill != "РЕМОНТ" or t.hp < t.maxhp * 0.6):
                    self.use_skill(t)
            for name, left in t.buff.items():
                if left > 0:
                    t.buff[name] = left - dt
            was = t.seen.get(0, 0)
            for k in t.seen:
                t.seen[k] -= dt
            t.by_player -= dt
            if t.team != 0:
                if was > 0 >= t.seen.get(0, 0) and t.alive:
                    t.ghost = [t.x, t.y, 8.0]  # где врага видели в последний раз
                elif t.ghost:
                    t.ghost[2] -= dt
                    if t.ghost[2] <= 0 or t.seen.get(0, 0) > 0 or not t.alive:
                        t.ghost = None
            if t.queue:
                t.queue_t -= dt
                if t.queue_t <= 0:
                    t.queue -= 1
                    t.queue_t = 0.22
                    self.launch(t, 0)
            if not t.alive and t.respawn > 0:
                t.respawn -= dt
                if t.respawn <= 0:
                    if t.player and self.mode == "revive":
                        self.buy_chosen()
                    if self.mode == "ffa":
                        spot = max(SPAWN_FFA, key=lambda s: min(
                            math.hypot(tile_center(*s)[0] - o.x, tile_center(*s)[1] - o.y)
                            for o in self.tanks if o.alive) if any(o.alive for o in self.tanks) else 0)
                        t.spawn(tile_center(*spot))
                    else:
                        t.spawn(t.home)
                    t.protect = 2.5 + t.perk("spawnshield")
        lit = p.alive and any(v > 0 for v in p.seen.values())
        self.lamp = self.lamp + dt if lit else 0.0
        self.vis_timer -= dt
        if self.vis_timer <= 0:
            self.vis_timer = 0.25
            self.update_visibility()
        if p.alive and p.player:  # после выхода из боя танком управляет бот
            if self.arty_map:  # пока целимся, арта стоит
                move, aim = (0.0, 0.0), None
            self.move(p, move[0], move[1], dt)
            if self.lock and (not self.lock.alive or not self.sees(p.team, self.lock)):
                self.lock = None
            if aim is not None:
                self.lock = None
                aim = self.assist(p, aim)
            elif self.lock:
                aim = self.lead_angle(p, self.lock)
            if aim is not None:
                self.pending = None
                self.aim_turret(p, aim, p.tturn * 1.5, dt)
            elif self.pending:
                self.turn_and_fire(dt)
        if self.mode == "revive":
            self.blood_clock += dt
            while self.blood_clock >= 1:  # капля крови каждую секунду
                self.blood_clock -= 1
                for t in self.tanks:
                    if t.lives > 0:
                        t.blood += 1 + t.perk("greed")
        if self.mines or self.strikes or self.smokes:
            self.update_skills(dt)
        self.path_budget = 1
        for t in self.tanks:
            if t.alive and not t.player:
                self.bot(t, dt)
        self.update_shells(dt)
        if self.lobs:
            self.update_lobs(dt)
        for tr in self.trails:
            tr[4] -= dt
        self.trails = [tr for tr in self.trails if tr[4] > 0]
        for tr in self.traced:
            tr[2] -= dt
        self.traced = [tr for tr in self.traced if tr[2] > 0]
        if not p.alive:
            self.arty_map = False
        elif self.arty_map and p.player:
            self.turn_gun(p, *self.arty_aim, dt)
        self.check_end(dt)

    # -- отрисовка
    def draw_shelling(self, surf, at, z):
        """круги падения, снаряды арты и их трассеры; at переводит мир в экран, z — масштаб"""
        line, circle = pygame.draw.line, pygame.draw.circle

        def arc(fx, fy, x, y, k):
            px, py = at(fx + (x - fx) * k, fy + (y - fy) * k)
            return int(px), int(py - math.sin(k * math.pi) * 180 * z)

        def trail(fx, fy, x, y, start, end, color, width):
            prev = arc(fx, fy, x, y, start)
            for n in range(1, 13):
                cur = arc(fx, fy, x, y, start + (end - start) * n / 12)
                line(surf, color, prev, cur, width)
                prev = cur

        for fx, fy, x, y, life, team in self.trails:  # след виден от самого орудия и гаснет
            k = min(1.0, life / 4.0)
            base = (255, 180, 60) if team == self.player.team else (255, 100, 70)
            trail(fx, fy, x, y, 0.0, 1.0, tuple(int(c * (0.45 + 0.55 * k)) for c in base), 2)
        for x, y, eta, total, src, dmg, blast, fx, fy in self.lobs:
            done = 1 - max(0, eta) / total
            own = src.team == self.player.team
            trail(fx, fy, x, y, 0.0, done, (255, 180, 60) if own else (255, 100, 70), 2)
            trail(fx, fy, x, y, max(0, done - 0.18), done, (255, 245, 190), 5)
            b = arc(fx, fy, x, y, done)
            circle(surf, (40, 40, 40), b, 7)
            circle(surf, (255, 210, 110), b, 4)

    def draw_sight(self, surf):
        """артиллерийский прицел: поле боя сверху в уменьшенном виде"""
        p, game, z = self.player, self.game, SIGHT_ZOOM
        vw, vh = int(W / z), int(H / z)
        ax, ay = self.arty_aim
        ox, oy = int(clamp(ax - vw / 2, 0, WW - vw)), int(clamp(ay - vh / 2, 0, WH - vh))
        self.origin = (ox, oy)
        size = int(CHUNK_PX * z)
        surf.fill((24, 28, 26))
        for cy in range(oy // CHUNK_PX, min((ROWS - 1) // CHUNK, (oy + vh) // CHUNK_PX) + 1):
            for cx in range(ox // CHUNK_PX, min((COLS - 1) // CHUNK, (ox + vw) // CHUNK_PX) + 1):
                img = self.small_chunks.get((cx, cy))
                if img is None:
                    img = self.small_chunks[cx, cy] = pygame.transform.scale(self.chunk(cx, cy), (size, size))
                surf.blit(img, (cx * size - int(ox * z), cy * size - int(oy * z)))

        def at(x, y):
            return (x - ox) * z, (y - oy) * z

        def pos(x, y):
            return int((x - ox) * z), int((y - oy) * z)
        circle, line = pygame.draw.circle, pygame.draw.line
        if self.mode == "capture":
            circle(surf, (240, 208, 80), pos(*CENTER), int(ZONE_R * z), 2)
        circle(surf, (235, 235, 215), pos(p.x, p.y), int(p.spec["range"] * z), 2)  # дальность орудия
        for t in self.tanks:
            if not t.alive or not self.visible(t):
                if t.ghost:
                    circle(surf, (200, 90, 80), pos(*t.ghost[:2]), int(t.r * z) + 4, 2)
                continue
            x, y = pos(t.x, t.y)
            if not (-60 < x < W + 60 and -60 < y < H + 60):
                continue
            col = (240, 214, 90) if t.player else (100, 210, 130) if t.team == 0 else (230, 90, 70)
            circle(surf, col, (x, y), int(t.r * z) + 6, 2)
            for idx, ang in ((0, t.angle), (1, t.turret)):
                img, dx, dy = game.sprite(t.cls, t.color, idx, ang, t.marks)
                small = pygame.transform.scale(img, (int(img.get_width() * z), int(img.get_height() * z)))
                surf.blit(small, (x + int(dx * z), y + int(dy * z)))
            surf.fill((20, 20, 20), (x - 21, y - 30, 42, 6))
            surf.fill(col, (x - 20, y - 29, int(40 * t.hp / t.maxhp), 4))
            if not t.player:
                game.text(surf, t.spec["name"], 17, (x, y - 39), (160, 240, 180) if t.team == 0 else (255, 160, 140))
        side = int(self.bush.get_width() * z)
        bush = pygame.transform.scale(self.bush, (side, side))
        for r in range(max(0, oy // TILE), min(ROWS, (oy + vh) // TILE + 2)):
            row = self.grid[r]
            for c in range(max(0, ox // TILE), min(COLS, (ox + vw) // TILE + 2)):
                if row[c] == BUSH:
                    surf.blit(bush, (int((c * TILE - 8 - ox) * z), int((r * TILE - 8 - oy) * z)))
        self.draw_shelling(surf, at, z)
        for q in self.parts:
            x, y = pos(q[0], q[1])
            surf.fill(q[6], (x, y, 1 + int(q[7] * q[4] / q[5] * 0.6), 1 + int(q[7] * q[4] / q[5] * 0.6)))
        aim = pos(ax, ay)
        gx, gy = pos(p.x, p.y)
        for n in range(1, 30):  # пунктир будущего полёта снаряда
            k = n / 30
            surf.fill((255, 235, 140), (int(gx + (aim[0] - gx) * k) - 2,
                                        int(gy + (aim[1] - gy) * k - math.sin(k * math.pi) * 180 * z) - 2, 4, 4))
        if self.ammo != 1:  # радиус взрыва; у бронебойного его нет
            circle(surf, (255, 225, 90), aim, int((p.spec["blast"] + (70 if self.ammo == 2 else 0)) * z), 2)
        circle(surf, (255, 225, 90), aim, 6, 1)
        for ux, uy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            line(surf, (255, 225, 90), (aim[0] + ux * 8, aim[1] + uy * 8), (aim[0] + ux * 28, aim[1] + uy * 28), 3)
        for x, y, msg, color, _ in self.texts:
            game.text(surf, msg, 24, pos(x, y), color)
        self.draw_header(surf)
        if self.msg_time > 0:
            game.text(surf, self.message, 24, (W / 2, 60), (255, 230, 140))

    def draw(self, surf, dt):
        p, game = self.player, self.game
        if self.arty_map and p.alive:
            self.draw_sight(surf)
            return
        focus = p
        if not p.alive and p.respawn <= 0:
            for t in self.tanks:
                if t.alive and t.team == 0:
                    focus = t
                    break
        off = self.cam_off
        if focus is not self.focus:  # плавный переезд камеры на другой танк
            off[0] += self.focus.x - focus.x
            off[1] += self.focus.y - focus.y
            self.focus = focus
        lead = (math.cos(focus.angle) * focus.v * 0.45, math.sin(focus.angle) * focus.v * 0.45) \
            if focus.alive else (0, 0)
        k = 1 - math.exp(-dt * 2.5)
        off[0] += (lead[0] - off[0]) * k
        off[1] += (lead[1] - off[1]) * k
        # свой танк и мир округляются одинаково, поэтому танк не дрожит
        ox = clamp(int(focus.x + 0.5) - W // 2 + int(round(off[0])), 0, WW - W)
        oy = clamp(int(focus.y + 0.5) - H // 2 + int(round(off[1])), 0, WH - H)
        self.view_at = (ox, oy)
        if self.shake > 0:
            amp = int(self.shake * 14) + 1
            ox = clamp(ox + random.randint(-amp, amp), 0, WW - W)
            oy = clamp(oy + random.randint(-amp, amp), 0, WH - H)
        self.origin = (ox, oy)
        self.draw_ground(surf, ox, oy)
        circle = pygame.draw.circle
        if self.mode == "capture":
            for i in range(64):
                a = i * math.tau / 64
                x, y = int(CENTER[0] + math.cos(a) * ZONE_R) - ox, int(CENTER[1] + math.sin(a) * ZONE_R) - oy
                if -4 < x < W + 4 and -4 < y < H + 4:
                    circle(surf, (240, 208, 80), (x, y), 4)

        def on_screen(x, y, pad=90):
            return -pad < x - ox < W + pad and -pad < y - oy < H + pad

        for x, y, arm, owner in self.mines:
            if on_screen(x, y):
                pos = (int(x - ox), int(y - oy))
                circle(surf, (40, 40, 36), pos, 9)
                circle(surf, (100, 210, 130) if owner.team == 0 else (230, 90, 70), pos, 4)
        for x, y, wait, _ in self.strikes:
            if on_screen(x, y):
                circle(surf, (230, 70, 50), (int(x - ox), int(y - oy)), 80, 2)
                circle(surf, (230, 70, 50), (int(x - ox), int(y - oy)), 6)
        for x, y, r in self.wrecks:
            if on_screen(x, y):
                circle(surf, (48, 44, 38), (int(x - ox), int(y - oy)), r + 6)
                surf.fill((30, 28, 26), (x - ox - r, y - oy - r * 0.6, r * 2, r * 1.2))
        for t in self.tanks:
            if not t.alive or not self.visible(t) or not on_screen(t.x, t.y):
                continue
            x, y = int(t.x + 0.5) - ox, int(t.y + 0.5) - oy
            if t.player:
                circle(surf, (240, 232, 150), (x, y), t.r + 14, 2)
            for idx, ang in ((0, t.angle), (1, t.turret)):
                img, dx, dy = game.sprite(t.cls, t.color, idx, ang, t.marks)
                surf.blit(img, (x + dx, y + dy))
            if t.protect > 0:
                circle(surf, (170, 200, 255), (x, y), t.r + 10, 3)

        for t in self.tanks:
            if t.ghost and on_screen(t.ghost[0], t.ghost[1]):
                pos = (int(t.ghost[0] - ox), int(t.ghost[1] - oy))
                circle(surf, (200, 90, 80), pos, t.r, 2)
                game.text(surf, "?", 34, pos, (230, 140, 130))
        for r in range(max(0, oy // TILE), min(ROWS, (oy + H) // TILE + 2)):
            row = self.grid[r]
            for c in range(max(0, ox // TILE), min(COLS, (ox + W) // TILE + 2)):
                if row[c] == BUSH:
                    surf.blit(self.bush, (c * TILE - 8 - ox, r * TILE - 8 - oy))
        for s in self.shells:
            x, y = s[0] - ox, s[1] - oy
            color = AMMO[s[6]][1]
            pygame.draw.line(surf, (255, 190, 80), (x - s[2] * 0.025, y - s[3] * 0.025), (x, y), 4)
            circle(surf, color, (int(x), int(y)), 6 if s[8] else 4)
        self.draw_shelling(surf, lambda x, y: (x - ox, y - oy), 1.0)
        for x, y, life in self.smokes:
            if on_screen(x, y):
                puff = game.disc(80, (176, 180, 184), 205)
                surf.blit(puff, (int(x - ox) - 80, int(y - oy) - 80))
        fill = surf.fill
        for q in self.parts:
            size = 1 + int(q[7] * q[4] / q[5])
            fill(q[6], (int(q[0] - ox), int(q[1] - oy), size, size))

        for t in self.tanks:
            if not t.alive or not self.visible(t) or not on_screen(t.x, t.y):
                continue
            x, y = int(t.x + 0.5) - ox, int(t.y + 0.5) - oy - t.r - 20
            fill((20, 20, 20), (x - 31, y - 1, 62, 8))
            col = (240, 214, 90) if t.player else (100, 210, 130) if t.team == 0 else (230, 90, 70)
            fill(col, (x - 30, y, int(60 * t.hp / t.maxhp), 6))
            name_color = (255, 255, 255) if t.player else (160, 240, 180) if t.team == 0 else (255, 150, 135)
            if t.spec is BOSS:
                game.text(surf, t.name, 18, (x, y - 9), name_color)
                continue
            game.text(surf, t.spec["name"], 16, (x, y - 8), name_color)
            game.text(surf, t.name, 19, (x, y - 22), name_color, raw=not t.player)
        if p.alive:
            x, y, a = p.x - ox, p.y - oy, p.turret
            if self.lock and self.lock.alive:  # рамка захвата
                lx, ly = int(self.lock.x - ox), int(self.lock.y - oy)
                half = self.lock.r + 14
                for sx in (-1, 1):
                    for sy in (-1, 1):
                        corner = (lx + sx * half, ly + sy * half)
                        pygame.draw.line(surf, (255, 214, 60), corner, (corner[0] - sx * 14, corner[1]), 4)
                        pygame.draw.line(surf, (255, 214, 60), corner, (corner[0], corner[1] - sy * 14), 4)
            aimed = self.sighted(p, a)
            if aimed:  # светофор: пунктир до танка красится по шансу пробития
                ammo = self.ammo if self.stock[self.ammo] else 0
                color = LIGHTS[self.verdict(p, aimed, a + math.pi, ammo)]
                ux, uy = math.cos(a), math.sin(a)
                far = max(90, math.hypot(aimed.x - p.x, aimed.y - p.y) - aimed.r * 0.5)
                d = p.r + 18
                while d < far:
                    e = min(far, d + 14)
                    start, stop = (x + ux * d, y + uy * d), (x + ux * e, y + uy * e)
                    pygame.draw.line(surf, (25, 25, 22), start, stop, 9)
                    pygame.draw.line(surf, color, start, stop, 5)
                    d += 24
                circle(surf, (25, 25, 22), (int(x + ux * far), int(y + uy * far)), 9)
                circle(surf, color, (int(x + ux * far), int(y + uy * far)), 7)
            else:
                for d in range(90, 340, 26):
                    fill((245, 240, 200), (int(x + math.cos(a) * d) - 2, int(y + math.sin(a) * d) - 2, 4, 4))
        for x, y, msg, col, _ in self.texts:
            game.text(surf, msg, 24, (x - ox, y - oy), col)
        self.draw_hud(surf)

    def draw_header(self, surf):
        g = self.game
        left = max(0, int(self.time))
        clock = "%d:%02d" % (left // 60, left % 60)
        if self.mode == "revive":
            left_lives = [sum(t.lives for t in self.tanks if t.team == team) for team in (0, 1)]
            head = "%d   %s   %d" % (left_lives[0], clock, left_lives[1])
        elif self.mode in ("capture", "boss"):
            alive = [sum(1 for t in self.tanks if t.alive and t.team == team) for team in (0, 1)]
            head = "%d   %s   %d" % (alive[0], clock, alive[1])
        elif self.mode == "team":
            head = "%d   %s   %d" % (self.score.get(0, 0), clock, self.score.get(1, 0))
        elif self.mode == "ffa":
            best = max([v for k, v in self.score.items() if k] or [0])
            head = "Вы %d   %s   Лидер %d" % (self.score.get(0, 0), clock, best)
        else:
            head = "Волна %d/8   врагов: %d" % (self.wave, sum(1 for t in self.tanks if t.alive and t.team))
        g.text(surf, head, 36, (W / 2, 24))

    def draw_hud(self, surf):
        g, p = self.game, self.player
        surf.blit(self.minimap, (10, 10))
        scale = MINI / TILE
        if self.mode == "capture":
            pygame.draw.circle(surf, (240, 208, 80), (int(10 + CENTER[0] * scale), int(10 + CENTER[1] * scale)),
                               int(ZONE_R * scale), 1)
        ox, oy = self.origin
        pygame.draw.rect(surf, (240, 240, 230), (10 + int(ox * scale), 10 + int(oy * scale),
                                                 int(W * scale), int(H * scale)), 1)
        for t in self.tanks:
            if t.alive and self.visible(t):
                col = (255, 240, 100) if t.player else (90, 240, 160) if t.team == 0 else (255, 70, 50)
                size = 10 if t.spec is BOSS else 5
                surf.fill(col, (int(10 + t.x * scale - size / 2), int(10 + t.y * scale - size / 2), size, size))

        for fx, fy, _, _, life, team in self.trails + [[q[7], q[8], 0, 0, 1, q[4].team] for q in self.lobs]:
            if team != p.team:  # по трассеру видно, где стоит вражеская арта
                pygame.draw.circle(surf, (255, 150, 40), (int(10 + fx * scale), int(10 + fy * scale)), 5, 2)
        for t in self.tanks:
            if t.ghost:
                pygame.draw.circle(surf, (190, 130, 120), (int(10 + t.ghost[0] * scale), int(10 + t.ghost[1] * scale)), 3, 1)
        if p.alive:
            pygame.draw.circle(surf, (230, 230, 230), (int(10 + p.x * scale), int(10 + p.y * scale)),
                               int(p.view * scale), 1)
        if self.lamp > (0.0 if "ghost" in p.perks else 1.0):  # вас заметили
            pygame.draw.circle(surf, (255, 214, 70), (W // 2, 122), 19)
            pygame.draw.circle(surf, (120, 80, 10), (W // 2, 122), 19, 3)
            surf.fill((70, 40, 0), (W // 2 - 3, 110, 6, 15))
            surf.fill((70, 40, 0), (W // 2 - 3, 129, 6, 6))
        self.draw_header(surf)
        if self.mode == "capture":
            for team, y in ((0, 46), (1, 58)):
                if self.capture[team] > 0:
                    col = (100, 210, 130) if team == 0 else (230, 90, 70)
                    surf.fill((20, 20, 20), (W / 2 - 101, y - 1, 202, 10))
                    surf.fill(col, (W / 2 - 100, y, int(2 * self.capture[team]), 8))
        elif self.mode == "boss" and self.boss.alive:
            surf.fill((20, 20, 20), (W / 2 - 202, 42, 404, 16))
            surf.fill((200, 60, 60), (W / 2 - 200, 44, int(400 * self.boss.hp / self.boss.maxhp), 12))
        if self.msg_time > 0 and not (self.mode == "revive" and not p.alive):
            g.text(surf, self.message, 26, (W / 2, 82))
        if not p.alive and p.respawn > 0 and self.mode != "revive":
            g.text(surf, "Возрождение через %d" % math.ceil(p.respawn), 48, (W / 2, H / 2))
        if self.mode == "revive":
            self.draw_blood(surf)
        if not p.alive:
            return

        surf.fill((20, 20, 20), (W / 2 - 132, H - 66, 264, 16))
        surf.fill((90, 190, 100), (W / 2 - 130, H - 64, int(260 * p.hp / p.maxhp), 12))
        g.text(surf, "%d / %d" % (math.ceil(p.hp), p.maxhp), 19, (W / 2, H - 58))
        g.text(surf, "%s   Урон: %d   Уничтожено: %d" % (p.spec["name"], p.dealt, p.kills), 21, (W / 2, H - 77))
        self.draw_status(surf)

    def draw_blood(self, surf):
        """слева: капли крови, жизни и купленные усиления"""
        p, g = self.player, self.game
        draw_drop(surf, 24, 156, 11)
        g.text(surf, str(int(p.blood)), 34, (42, 157), anchor="midleft")
        for n in range(LIVES):
            draw_heart(surf, 24 + n * 30, 188, 11, (240, 150, 40) if n < p.lives else (90, 90, 90))
        if p.perks:  # значки рисуются один раз и потом берутся готовыми
            owned = frozenset(p.perks)
            if owned != self.icon_key:
                keys = sorted(owned, key=lambda k: (PERKS[k][1], k))[:16]
                self.icon_key = owned
                self.icon_row = pygame.Surface((144, 144), pygame.SRCALPHA)
                for n, key in enumerate(keys):
                    x, y = 18 + n % 4 * 36, 18 + n // 4 * 36
                    pygame.draw.circle(self.icon_row, (20, 24, 30), (x, y), 16)
                    pygame.draw.circle(self.icon_row, PERK_COLOR[PERKS[key][1]], (x, y), 16, 2)
                    draw_perk(self.icon_row, PERKS[key][3], x, y, 9)
            surf.blit(self.icon_row, (8, 206))

    def draw_status(self, surf):
        """панели видны только при повреждениях: модули снизу, раненый экипаж над ними"""
        p, g = self.player, self.game
        if not p.alive:
            return
        parts = tuple(p.state[k] for k in PARTS)
        img = g.status_panel(PARTS, parts, 54, 42)
        if any(parts):
            surf.blit(img, (W // 2 - img.get_width() // 2, H - 46))
        x = W // 2 - img.get_width() // 2 - 82
        surf.blit(g.speed_box, (x, H - 46))
        g.text(surf, "%d" % round(abs(p.v) * 0.3) if p.alive else "0", 32, (x + 38, H - 33))
        g.text(surf, "км/ч", 18, (x + 38, H - 13), (190, 200, 180))
        crew = tuple(p.state[k] for k in CREWMEN)
        if any(crew):
            img = g.status_panel(CREWMEN, crew, 44, 38)
            surf.blit(img, (W // 2 - img.get_width() // 2, H - 126))


class Replay:
    """просмотр записанного боя: пауза, перемотка, скорость, камера на любом танке"""
    chunk = Battle.chunk
    draw_ground = Battle.draw_ground

    def __init__(self, game, data):
        self.game, self.data = game, data
        self.theme = MAPS[data["map"]]
        self.bush = make_bush(self.theme)
        self.frames = data["frames"]
        self.length = (len(self.frames) - 1) * REPLAY_STEP
        self.t, self.speed, self.paused, self.follow = 0.0, 1, False, 0
        self.cam = None
        self.reset_map()

    def reset_map(self):
        self.grid = [list(row) for row in self.data["grid"]]
        self.chunks, self.broken = {}, 0

    def sync_map(self, frame):
        """разбитые к этому моменту ящики; после перемотки назад карта строится заново"""
        breaks = self.data["breaks"]
        if self.broken and breaks[self.broken - 1][0] > frame:
            self.reset_map()
        while self.broken < len(breaks) and breaks[self.broken][0] <= frame:
            _, c, r = breaks[self.broken]
            self.grid[r][c] = EMPTY
            self.chunks.pop((c // CHUNK, r // CHUNK), None)
            self.broken += 1

    def tanks_at(self, frame, part):
        now = self.frames[frame][0]
        after = {q[0]: q for q in self.frames[min(frame + 1, len(self.frames) - 1)][0]}
        for q in now:
            i, x, y, a, tu, hp, fire = q
            n = after.get(i)
            if n and abs(n[1] - x) < 200 and abs(n[2] - y) < 200:
                x += (n[1] - x) * part
                y += (n[2] - y) * part
                a += ((n[3] - a + 180) % 360 - 180) * part
                tu += ((n[4] - tu + 180) % 360 - 180) * part
            yield i, x, y, math.radians(a), math.radians(tu), hp, fire

    def run(self, dt):
        g, s = self.game, self.game.canvas
        if not self.paused:
            self.t = min(self.length, self.t + dt * self.speed)
        frame = min(int(self.t / REPLAY_STEP), len(self.frames) - 1)
        part = self.t / REPLAY_STEP - frame
        self.sync_map(frame)
        meta = self.data["tanks"]
        live = list(self.tanks_at(frame, part))
        focus = next((q for q in live if q[0] == self.follow), None)
        if focus:
            self.cam = (focus[1], focus[2])
        elif self.cam is None:
            self.cam = (live[0][1], live[0][2]) if live else CENTER
        ox = clamp(int(self.cam[0]) - W // 2, 0, WW - W)
        oy = clamp(int(self.cam[1]) - H // 2, 0, WH - H)
        self.draw_ground(s, ox, oy)
        for i, x, y, a, tu, hp, fire in live:
            tid, color, name, team, maxhp, marks = meta[i]
            if not (-90 < x - ox < W + 90 and -90 < y - oy < H + 90):
                continue
            cls = BY_ID.get(tid, len(CLASSES))
            for idx, ang in ((0, a), (1, tu)):
                img, dx, dy = g.sprite(cls, tuple(color), idx, ang, marks)
                s.blit(img, (int(x - ox) + dx, int(y - oy) + dy))
            if fire:
                for k in range(3):
                    spot = (int(x - ox) + random.randint(-12, 12), int(y - oy) + random.randint(-16, 8))
                    pygame.draw.circle(s, random.choice(((255, 120, 30), (255, 190, 60))), spot, random.randint(3, 7))
        for r in range(max(0, oy // TILE), min(ROWS, (oy + H) // TILE + 2)):
            for c in range(max(0, ox // TILE), min(COLS, (ox + W) // TILE + 2)):
                if self.grid[r][c] == BUSH:
                    s.blit(self.bush, (c * TILE - 8 - ox, r * TILE - 8 - oy))
        for x, y, vx, vy, kind in self.frames[frame][1]:
            x, y = x + vx * part * REPLAY_STEP - ox, y + vy * part * REPLAY_STEP - oy
            pygame.draw.line(s, (255, 190, 80), (x - vx * 0.025, y - vy * 0.025), (x, y), 4)
            pygame.draw.circle(s, AMMO[kind][1], (int(x), int(y)), 4)
        for at, x, y, n, color in self.data["events"]:  # взрывы и вспышки
            age = self.t - at * REPLAY_STEP
            if 0 <= age < 0.5:
                for k in range(min(n, 24)):
                    a = k * 2.4
                    far = (20 + k * 3) * age * 2
                    size = max(1, int(9 * (1 - age * 2)))
                    s.fill(color, (int(x + math.cos(a) * far - ox), int(y + math.sin(a) * far - oy), size, size))
        for i, x, y, a, tu, hp, fire in live:
            tid, color, name, team, maxhp, marks = meta[i]
            px, py = int(x - ox), int(y - oy) - 46
            if -40 < px < W + 40 and 0 < py < H:
                s.fill((20, 20, 20), (px - 31, py - 1, 62, 8))
                col = (240, 214, 90) if i == 0 else (100, 210, 130) if team == 0 else (230, 90, 70)
                s.fill(col, (px - 30, py, int(60 * min(1, hp / maxhp)), 6))
                if tid == "boss":
                    g.text(s, name, 18, (px, py - 9), col)
                else:
                    g.text(s, CLASSES[BY_ID[tid]]["name"] if tid in BY_ID else "", 16, (px, py - 8), col)
                    g.text(s, name, 19, (px, py - 22), col, raw=i != 0)
        self.controls(s, meta, live)

    def controls(self, s, meta, live):
        g = self.game
        clock = lambda v: "%d:%02d" % (v // 60, v % 60)
        g.text(s, "%s / %s" % (clock(int(self.t)), clock(int(self.length))), 34, (W / 2, 24))
        if g.button((14, 12, 140, 48), "< Назад", 30):
            g.back()
            return
        if g.button((W - 226, 12, 212, 48), "Другой танк", 26) and live:
            ids = [q[0] for q in live]
            self.follow = next((i for i in ids if i > self.follow), ids[0])
        g.text(s, meta[self.follow][2], 24, (W - 120, 76), raw=self.follow != 0)
        bar = pygame.Rect(40, H - 92, W - 80, 14)
        pygame.draw.rect(s, (30, 34, 30), bar, border_radius=7)
        pygame.draw.rect(s, (240, 214, 90), (bar.x, bar.y, max(8, int(bar.w * self.t / max(0.1, self.length))), 14),
                         border_radius=7)
        for f in list(g.fingers.values()):  # перемотка пальцем по полосе
            if bar.inflate(20, 36).collidepoint(f["start"]):
                self.t = self.length * clamp((f["pos"][0] - bar.x) / bar.w, 0, 1)
        if g.button((250, H - 66, 100, 52), "-10 с", 28):
            self.t = max(0.0, self.t - 10)
        if g.button((360, H - 66, 140, 52), "Пуск" if self.paused else "Пауза", 28):
            self.paused = not self.paused
            if not self.paused and self.t >= self.length:
                self.t = 0.0
        if g.button((510, H - 66, 100, 52), "+10 с", 28):
            self.t = min(self.length, self.t + 10)
        if g.button((620, H - 66, 90, 52), "x%d" % self.speed, 30):
            self.speed = {1: 2, 2: 4, 4: 1}[self.speed]


# ---------------------------------------------------------------- игра и интерфейс
FIRE_AT, AMMO_AT = (W - 82, H - 82), (W - 190, H - 52)
SIGHT_AT, SKILL_AT = (W - 182, H - 154), (W - 286, H - 52)
GEAR_AT = [(W - 46, H - 414), (W - 46, H - 330), (W - 46, H - 246)]  # снаряжение: столбиком у правого края
STICK_AT, STICK_R = (118, H - 128), 70  # джойстик движения стоит на месте
SIGHT_ZOOM = 0.5  # в прицеле арты поле видно вдвое шире
ARTY_CLOSE = (8, H - 78, 112, 62)
BUTTONS = [("fire", FIRE_AT, 68), ("ammo", AMMO_AT, 44), ("skill", SKILL_AT, 44), ("sight", SIGHT_AT, 44)]


# ---------------------------------------------------------------- языки
# Внутри игры все строки русские, перевод происходит при выводе на экран.
LANGS = [("en", "English"), ("ru", "Русский"), ("uk", "Українська"), ("de", "Deutsch"), ("fr", "Français"),
         ("es", "Español"), ("pt", "Português"), ("pl", "Polski")]
COLUMNS = ("ru", "en", "uk", "de", "fr", "es", "pt", "pl")  # порядок столбцов в таблице TRANSLATIONS
CYRILLIC = re.compile("[\u0400-\u04ff]")
SPEC = re.compile(r"%%|%\+?\d*\.?\d*[dsf]|\{\}")
GROUPS = {"s": "(.*?)", "d": r"([-+]?\d+)", "f": r"([-+]?\d+\.\d+)", "}": "(.+?)"}
# названия танков: (что заменить, латиницей, по-украински)
NAME_PARTS = (("Объект", "Object", "Об'єкт"), ("(кит.)", "(CN)", "(кит.)"), ("(яп.)", "(JP)", "(яп.)"),
              ("обр.", "mod.", "зр."), ("обл.", "lt.", "полегш."), ("ИС", "IS", "ІС"))
LATIN = str.maketrans("АБВИКЛМПСТУ", "ABVIKLMPSTU")


class Translator:
    def __init__(self):
        self.lang, self.memo, self.names = "en", {}, set()
        self.exact, self.patterns = {}, []
        for line in TRANSLATIONS.split("\n"):
            row = line.split("~")
            if len(row) != len(COLUMNS):
                continue
            source = row[0]
            if all(m == "%%" for m in SPEC.findall(source)):
                self.exact[source.replace("%%", "%")] = [v.replace("%%", "%") for v in row]
                continue
            pattern, last = [], 0
            for m in SPEC.finditer(source):
                pattern.append(re.escape(source[last:m.start()]))
                pattern.append("%" if m.group() == "%%" else GROUPS[m.group()[-1]])
                last = m.end()
            pattern.append(re.escape(source[last:]))
            self.patterns.append((len(SPEC.sub("", source)), re.compile("".join(pattern)), row))
        self.patterns.sort(key=lambda p: -p[0])  # сначала самые подробные шаблоны

    def set(self, lang):
        self.lang = lang if lang in COLUMNS else "en"
        self.memo.clear()

    def __call__(self, msg):
        if self.lang == "ru" or not CYRILLIC.search(msg):
            return msg
        out = self.memo.get(msg)
        if out is None:
            if len(self.memo) > 3000:
                self.memo.clear()
            out = self.memo[msg] = self.find(msg)
        return out

    def tank(self, name):
        for source, latin, ukrainian in NAME_PARTS:
            name = name.replace(source, ukrainian if self.lang == "uk" else latin)
        return name if self.lang == "uk" else name.translate(LATIN)

    def find(self, msg):
        column = COLUMNS.index(self.lang)
        row = self.exact.get(msg)
        if row:
            return row[column]
        if msg in self.names:
            return self.tank(msg)
        for _, pattern, row in self.patterns:
            m = pattern.fullmatch(msg)
            if m:
                values = iter(m.groups())
                return SPEC.sub(lambda x: "%" if x.group() == "%%" else self(next(values)), row[column])
        number, _, rest = msg.partition(" ")  # «-63 в борт»
        if rest and number.lstrip("+-").isdigit() and rest in self.exact:
            return number + " " + self(rest)
        # строка склеена из нескольких частей: переводим каждую
        for separator in (".  ", "   ", ":  ", ": ", ",  ", ", ", " / ", "  "):
            if separator in msg:
                return separator.join(self(part) for part in msg.split(separator))
        for tail in (" III", " II", " I", " >", "!", "...", "_"):
            if msg.endswith(tail):
                return self(msg[:-len(tail)]) + tail
        return msg


TRANSLATIONS = """
СТАЛЬНОЙ ОВРАГ~STEEL RAVINE~СТАЛЕВИЙ ЯР~STAHLSCHLUCHT~RAVIN D'ACIER~BARRANCO DE ACERO~RAVINA DE AÇO~STALOWY WĄWÓZ
Стальной Овраг~Steel Ravine~Сталевий Яр~Stahlschlucht~Ravin d'Acier~Barranco de Acero~Ravina de Aço~Stalowy Wąwóz
СТ~MT~СТ~MP~MT~MT~MT~CzŚ
ЛТ~LT~ЛТ~LP~LT~LT~LT~CzL
ТТ~HT~ВТ~SP~HT~HT~HT~CzC
ПТ~TD~ПТ~JP~CC~CC~CC~NC
ПТ-САУ~tank destroyer~ПТ-САУ~Jagdpanzer~chasseur de chars~cazacarros~caça-tanques~niszczyciel czołgów
ПТ-САУ %s~tank destroyer %s~ПТ-САУ %s~Jagdpanzer %s~chasseur de chars %s~cazacarros %s~caça-tanques %s~niszczyciel czołgów %s
лёгкий танк~light tank~легкий танк~leichter Panzer~char léger~carro ligero~tanque leve~czołg lekki
средний танк~medium tank~середній танк~mittlerer Panzer~char moyen~carro medio~tanque médio~czołg średni
тяжёлый танк~heavy tank~важкий танк~schwerer Panzer~char lourd~carro pesado~tanque pesado~czołg ciężki
лёгкий танк %s~light tank %s~легкий танк %s~leichter Panzer %s~char léger %s~carro ligero %s~tanque leve %s~czołg lekki %s
средний танк %s~medium tank %s~середній танк %s~mittlerer Panzer %s~char moyen %s~carro medio %s~tanque médio %s~czołg średni %s
тяжёлый танк %s~heavy tank %s~важкий танк %s~schwerer Panzer %s~char lourd %s~carro pesado %s~tanque pesado %s~czołg ciężki %s
СССР~USSR~СРСР~UdSSR~URSS~URSS~URSS~ZSRR
Германия~Germany~Німеччина~Deutschland~Allemagne~Alemania~Alemanha~Niemcy
США~USA~США~USA~USA~EE. UU.~EUA~USA
Британия~Britain~Британія~Britannien~Royaume-Uni~Reino Unido~Reino Unido~Brytania
Франция~France~Франція~Frankreich~France~Francia~França~Francja
Япония~Japan~Японія~Japan~Japon~Japón~Japão~Japonia
Китай~China~Китай~China~Chine~China~China~Chiny
Европа~Europe~Європа~Europa~Europe~Europa~Europa~Europa
Орудие II~Gun II~Гармата II~Kanone II~Canon II~Cañón II~Canhão II~Działo II
Орудие III~Gun III~Гармата III~Kanone III~Canon III~Cañón III~Canhão III~Działo III
Башня II~Turret II~Башта II~Turm II~Tourelle II~Torreta II~Torre II~Wieża II
Рубка II~Casemate II~Рубка II~Kasematte II~Casemate II~Casamata II~Casamata II~Kazamata II
Двигатель II~Engine II~Двигун II~Motor II~Moteur II~Motor II~Motor II~Silnik II
Двигатель III~Engine III~Двигун III~Motor III~Moteur III~Motor III~Motor III~Silnik III
Ходовая II~Suspension II~Ходова II~Laufwerk II~Suspension II~Suspensión II~Suspensão II~Zawieszenie II
+10%% урона~+10%% damage~+10%% шкоди~+10%% Schaden~+10%% de dégâts~+10%% de daño~+10%% de dano~+10%% obrażeń
+12%% урона, быстрее заряжается~+12%% damage, faster reload~+12%% шкоди, швидше заряджання~+12%% Schaden, lädt schneller~+12%% dégâts, recharge rapide~+12%% daño, recarga rápida~+12%% dano, recarga rápida~+12%% obrażeń, szybsze ładowanie
прочность, обзор, поворот башни~HP, view range, turret speed~міцність, огляд, поворот башти~LP, Sicht, Turmdrehung~PV, vision, rotation tourelle~vida, visión, giro de torreta~vida, visão, giro da torre~wytrzymałość, widoczność, obrót wieży
прочность, обзор, наведение орудия~HP, view range, gun traverse~міцність, огляд, наведення гармати~LP, Sicht, Richtgeschwindigkeit~PV, vision, pointage~vida, visión, puntería~vida, visão, pontaria~wytrzymałość, widoczność, celowanie
+6%% скорости~+6%% speed~+6%% швидкості~+6%% Tempo~+6%% de vitesse~+6%% de velocidad~+6%% de velocidade~+6%% prędkości
+22%% поворотливости~+22%% agility~+22%% поворотливості~+22%% Wendigkeit~+22%% de maniabilité~+22%% de agilidad~+22%% de agilidade~+22%% zwrotności
премиум~premium~преміум~Premium~premium~premium~premium~premium
коллекционный~collector~колекційний~Sammler~de collection~de colección~de coleção~kolekcjonerski
Огневая мощь~Firepower~Вогнева міць~Feuerkraft~Puissance de feu~Potencia de fuego~Poder de fogo~Siła ognia
Досылатель~Rammer~Досилач~Ansetzer~Refouloir~Atacador~Carregador~Dosyłacz
-8%% перезарядки~-8%% reload time~-8%% перезаряджання~-8%% Ladezeit~-8%% de recharge~-8%% de recarga~-8%% de recarga~-8%% czasu ładowania
Калибровка~Calibration~Калібрування~Kalibrierung~Calibrage~Calibración~Calibração~Kalibracja
+8%% урона~+8%% damage~+8%% шкоди~+8%% Schaden~+8%% de dégâts~+8%% de daño~+8%% de dano~+8%% obrażeń
Живучесть~Vitality~Живучість~Haltbarkeit~Survie~Resistencia~Resistência~Żywotność
Усиление~Reinforcement~Підсилення~Verstärkung~Renfort~Refuerzo~Reforço~Wzmocnienie
+10%% прочности~+10%% HP~+10%% міцності~+10%% LP~+10%% de PV~+10%% de vida~+10%% de vida~+10%% wytrzymałości
Экраны~Spaced armor~Екрани~Schürzen~Jupes blindées~Faldones~Saias blindadas~Ekrany
-8%% урона по вам~-8%% damage taken~-8%% шкоди по вас~-8%% erlittener Schaden~-8%% de dégâts subis~-8%% de daño recibido~-8%% de dano recebido~-8%% otrzymanych obrażeń
Разведка и ход~Scouting and speed~Розвідка і хід~Aufklärung und Tempo~Reconnaissance et vitesse~Exploración y marcha~Reconhecimento e marcha~Zwiad i jazda
Оптика~Optics~Оптика~Optik~Optiques~Óptica~Ótica~Optyka
+60 обзора~+60 view range~+60 огляду~+60 Sichtweite~+60 de vision~+60 de visión~+60 de visão~+60 widoczności
Форсаж~Boost~Форсаж~Turbo~Suralimentation~Turbo~Turbo~Dopalacz
+8%% скорости~+8%% speed~+8%% швидкості~+8%% Tempo~+8%% de vitesse~+8%% de velocidad~+8%% de velocidade~+8%% prędkości
Наводчик~Gunner~Навідник~Richtschütze~Tireur~Artillero~Artilheiro~Celowniczy
+2%% урона~+2%% damage~+2%% шкоди~+2%% Schaden~+2%% de dégâts~+2%% de daño~+2%% de dano~+2%% obrażeń
Заряжающий~Loader~Заряджаючий~Ladeschütze~Chargeur~Cargador~Municiador~Ładowniczy
-2%% перезарядки~-2%% reload time~-2%% перезаряджання~-2%% Ladezeit~-2%% de recharge~-2%% de recarga~-2%% de recarga~-2%% czasu ładowania
Механик-водитель~Driver~Мехвод~Fahrer~Pilote~Conductor~Motorista~Kierowca
Механик~Mechanic~Механік~Mechaniker~Mécanicien~Mecánico~Mecânico~Mechanik
+3%% поворота~+3%% traverse~+3%% повороту~+3%% Drehung~+3%% de rotation~+3%% de giro~+3%% de giro~+3%% obrotu
Командир~Commander~Командир~Kommandant~Chef de char~Comandante~Comandante~Dowódca
+15 обзора~+15 view range~+15 огляду~+15 Sicht~+15 de vision~+15 de visión~+15 de visão~+15 widoczności
%s за уровень, %d серебра~%s per level, %d silver~%s за рівень, %d срібла~%s je Stufe, %d Silber~%s par niveau, %d argent~%s por nivel, %d plata~%s por nível, %d prata~%s na poziom, %d srebra
максимум~maximum~максимум~Maximum~maximum~máximo~máximo~maksimum
Возрождение~Revival~Відродження~Wiedergeburt~Renaissance~Renacer~Renascimento~Odrodzenie
Мотор~Engine power~Мотор~Motorkraft~Moteur~Motor~Motor~Silnik
+{}%% к скорости|танка~+{}%% tank|speed~+{}%% до швидкості|танка~+{}%% Tempo|des Panzers~+{}%% de vitesse|du char~+{}%% de velocidad|del carro~+{}%% de velocidade|do tanque~+{}%% prędkości|czołgu
Фортуна~Fortune~Фортуна~Glück~Fortune~Fortuna~Fortuna~Fortuna
{}%% шанс нанести|максимальный урон~{}%% chance to deal|maximum damage~{}%% шанс завдати|макс. шкоди~{}%% Chance auf|maximalen Schaden~{}%% de chances de|dégâts maximaux~{}%% de probabilidad|de daño máximo~{}%% de chance de|dano máximo~{}%% szans na|maks. obrażenia
Крепкая броня~Tough armor~Міцна броня~Starke Panzerung~Blindage solide~Blindaje duro~Blindagem forte~Twardy pancerz
-{}%% урона|по вам~-{}%% damage|taken~-{}%% шкоди|по вас~-{}%% erlittener|Schaden~-{}%% de dégâts|subis~-{}%% de daño|recibido~-{}%% de dano|recebido~-{}%% otrzymanych|obrażeń
Быстрые руки~Quick hands~Швидкі руки~Flinke Hände~Mains rapides~Manos rápidas~Mãos rápidas~Szybkie ręce
перезарядка|быстрее на {}%%~reload|{}%% faster~перезаряджання|швидше на {}%%~Nachladen|{}%% schneller~recharge|{}%% plus rapide~recarga|{}%% más rápida~recarga|{}%% mais rápida~ładowanie|szybsze o {}%%
Орлиный глаз~Eagle eye~Орлине око~Adlerauge~Œil d'aigle~Ojo de águila~Olho de águia~Sokole oko
+{}%% к обзору~+{}%% view range~+{}%% до огляду~+{}%% Sichtweite~+{}%% de vision~+{}%% de visión~+{}%% de visão~+{}%% widoczności
Вампир~Vampire~Вампір~Vampir~Vampire~Vampiro~Vampiro~Wampir
{}%% нанесённого|урона возвращает|прочность~{}%% of damage|dealt restores|your HP~{}%% завданої|шкоди повертає|міцність~{}%% des Schadens|stellt LP|wieder her~{}%% des dégâts|infligés rendent|des PV~el {}%% del daño|causado devuelve|vida~{}%% do dano|causado devolve|vida~{}%% zadanych|obrażeń wraca|jako zdrowie
Калибр~Caliber~Калібр~Kaliber~Calibre~Calibre~Calibre~Kaliber
+{}%% к урону~+{}%% damage~+{}%% до шкоди~+{}%% Schaden~+{}%% de dégâts~+{}%% de daño~+{}%% de dano~+{}%% obrażeń
+{}%% к прочности~+{}%% HP~+{}%% до міцності~+{}%% LP~+{}%% de PV~+{}%% de vida~+{}%% de vida~+{}%% wytrzymałości
Регенерация~Regeneration~Регенерація~Regeneration~Régénération~Regeneración~Regeneração~Regeneracja
+{}%% прочности|каждую секунду~+{}%% HP|every second~+{}%% міцності|щосекунди~+{}%% LP|pro Sekunde~+{}%% de PV|par seconde~+{}%% de vida|por segundo~+{}%% de vida|por segundo~+{}%% zdrowia|na sekundę
Юркость~Nimble~Спритність~Wendig~Agilité~Agilidad~Agilidade~Zwinność
корпус крутится|на {}%% быстрее~hull turns|{}%% faster~корпус крутиться|на {}%% швидше~Wanne dreht|{}%% schneller~la caisse tourne|{}%% plus vite~el casco gira|{}%% más rápido~o casco gira|{}%% mais rápido~kadłub kręci się|o {}%% szybciej
Привод башни~Turret drive~Привід башти~Turmantrieb~Moteur de tourelle~Motor de torreta~Motor da torre~Napęd wieży
орудие наводится|на {}%% быстрее~gun aims|{}%% faster~гармата наводиться|на {}%% швидше~Kanone zielt|{}%% schneller~le canon vise|{}%% plus vite~el cañón apunta|{}%% más rápido~o canhão mira|{}%% mais rápido~działo celuje|o {}%% szybciej
Липкий снаряд~Sticky shell~Липкий снаряд~Klebegranate~Obus collant~Proyectil pegajoso~Projétil pegajoso~Lepki pocisk
попадание замедляет|врага на {}%%|на 2 секунды~hits slow the|enemy by {}%%|for 2 seconds~влучання сповільнює|ворога на {}%%|на 2 секунди~Treffer bremsen|den Gegner um {}%%|für 2 Sekunden~un impact ralentit|l'ennemi de {}%%|pendant 2 s~un impacto frena|al enemigo un {}%%|2 segundos~acerto reduz a|velocidade em {}%%|por 2 segundos~trafienie spowalnia|wroga o {}%%|na 2 sekundy
Маскхалат~Camo net~Маскхалат~Tarnnetz~Filet de camouflage~Red de camuflaje~Rede de camuflagem~Siatka maskująca
+{}%% к маскировке~+{}%% concealment~+{}%% до маскування~+{}%% Tarnung~+{}%% de camouflage~+{}%% de camuflaje~+{}%% de camuflagem~+{}%% kamuflażu
Порох~Gunpowder~Порох~Treibladung~Poudre~Pólvora~Pólvora~Proch
снаряды летят|на {}%% быстрее~shells fly|{}%% faster~снаряди летять|на {}%% швидше~Granaten fliegen|{}%% schneller~obus|{}%% plus rapides~proyectiles|{}%% más rápidos~projéteis|{}%% mais rápidos~pociski lecą|o {}%% szybciej
модули чинятся|на {}%% быстрее~modules repair|{}%% faster~модулі лагодяться|на {}%% швидше~Module werden|{}%% schneller repariert~modules réparés|{}%% plus vite~módulos reparados|{}%% más rápido~módulos consertados|{}%% mais rápido~naprawa modułów|o {}%% szybsza
Лобовая плита~Front plate~Лобова плита~Frontplatte~Plaque frontale~Placa frontal~Placa frontal~Płyta czołowa
-{}%% урона|в лоб~-{}%% damage|to the front~-{}%% шкоди|в лоб~-{}%% Schaden|an der Front~-{}%% de dégâts|de face~-{}%% de daño|frontal~-{}%% de dano|frontal~-{}%% obrażeń|od przodu
в лоб~front~в лоб~Front~de face~frontal~frontal~przód
Бортовые экраны~Side skirts~Бортові екрани~Seitenschürzen~Jupes latérales~Faldones laterales~Saias laterais~Ekrany boczne
-{}%% урона|в борт и корму~-{}%% damage to|sides and rear~-{}%% шкоди|в борт і корму~-{}%% Schaden an|Seite und Heck~-{}%% de dégâts|flancs et arrière~-{}%% de daño en|flancos y trasera~-{}%% de dano nas|laterais e traseira~-{}%% obrażeń|w bok i tył
в борт~side~в борт~Seite~de flanc~lateral~lateral~bok
Добивание~Finisher~Добивання~Todesstoß~Coup de grâce~Remate~Golpe final~Dobijanie
+{}%% урона по врагу|с прочностью ниже 40%%~+{}%% damage to foes|below 40%% HP~+{}%% шкоди ворогу|з міцністю нижче 40%%~+{}%% Schaden gegen|Gegner unter 40%% LP~+{}%% de dégâts sur|cible sous 40%% PV~+{}%% de daño a|rivales bajo 40%%~+{}%% de dano em|alvos abaixo de 40%%~+{}%% obrażeń przy|wrogu poniżej 40%%
Первый удар~First strike~Перший удар~Erstschlag~Première frappe~Primer golpe~Primeiro golpe~Pierwszy cios
+{}%% урона по врагу|с прочностью выше 90%%~+{}%% damage to foes|above 90%% HP~+{}%% шкоди ворогу|з міцністю вище 90%%~+{}%% Schaden gegen|Gegner über 90%% LP~+{}%% de dégâts sur|cible à plus de 90%%~+{}%% de daño a|rivales sobre 90%%~+{}%% de dano em|alvos acima de 90%%~+{}%% obrażeń przy|wrogu powyżej 90%%
Ближний бой~Close combat~Ближній бій~Nahkampf~Combat rapproché~Combate cercano~Combate próximo~Walka z bliska
+{}%% урона|вблизи~+{}%% damage|up close~+{}%% шкоди|зблизька~+{}%% Schaden|im Nahkampf~+{}%% de dégâts|de près~+{}%% de daño|de cerca~+{}%% de dano|de perto~+{}%% obrażeń|z bliska
Снайпер~Sniper~Снайпер~Scharfschütze~Tireur d'élite~Francotirador~Atirador~Snajper
+{}%% урона|издалека~+{}%% damage|at long range~+{}%% шкоди|здалеку~+{}%% Schaden|auf Distanz~+{}%% de dégâts|de loin~+{}%% de daño|de lejos~+{}%% de dano|de longe~+{}%% obrażeń|z daleka
Бастион~Bastion~Бастіон~Bastion~Bastion~Bastión~Bastião~Bastion
-{}%% урона,|пока стоите~-{}%% damage|while still~-{}%% шкоди,|поки стоїте~-{}%% Schaden|im Stand~-{}%% de dégâts|à l'arrêt~-{}%% de daño|detenido~-{}%% de dano|parado~-{}%% obrażeń|w bezruchu
Ярость~Rage~Лють~Wut~Rage~Furia~Fúria~Furia
+{}%% урона, когда|прочность ниже 35%%~+{}%% damage when|HP below 35%%~+{}%% шкоди, коли|міцність нижче 35%%~+{}%% Schaden bei|unter 35%% LP~+{}%% de dégâts sous|35%% de PV~+{}%% de daño con|menos de 35%%~+{}%% de dano com|menos de 35%%~+{}%% obrażeń gdy|zdrowie < 35%%
Жажда~Thirst~Жага~Durst~Soif~Sed~Sede~Pragnienie
{} капли за|секунду вместо одной~{} drops per|second instead of 1~{} краплі за|секунду замість однієї~{} Tropfen pro|Sekunde statt 1~{} gouttes par|seconde au lieu d'1~{} gotas por|segundo en vez de 1~{} gotas por|segundo em vez de 1~{} krople na|sekundę zamiast 1
Охотник за головами~Bounty hunter~Мисливець за головами~Kopfgeldjäger~Chasseur de primes~Cazarrecompensas~Caçador de prêmios~Łowca głów
+{} капель|за уничтожение~+{} drops|per kill~+{} крапель|за знищення~+{} Tropfen|pro Abschuss~+{} gouttes|par élimination~+{} gotas|por baja~+{} gotas|por abate~+{} kropli|za zniszczenie
Шипы~Thorns~Шипи~Dornen~Épines~Espinas~Espinhos~Kolce
{}%% урона|возвращается врагу|(не добивает)~{}%% of damage|returns to enemy|(cannot kill)~{}%% шкоди|повертається ворогу|(не добиває)~{}%% Schaden|zurück an Gegner|(tötet nicht)~{}%% des dégâts|renvoyés|(non mortel)~{}%% del daño|vuelve al rival|(no remata)~{}%% do dano|volta ao rival|(não mata)~{}%% obrażeń|wraca do wroga|(nie dobija)
Щит возрождения~Respawn shield~Щит відродження~Einstiegsschutz~Bouclier de retour~Escudo de regreso~Escudo de retorno~Tarcza odrodzenia
защита после|возрождения|дольше на {} с~respawn|protection|{} s longer~захист після|відродження|довший на {} с~Schutz nach|dem Einstieg|{} s länger~protection au|retour allongée|de {} s~protección al|reaparecer|{} s más~proteção ao|renascer|{} s a mais~ochrona po|odrodzeniu|dłuższa o {} s
Меткий выстрел~Precise shot~Влучний постріл~Präzisionsschuss~Tir précis~Tiro certero~Tiro certeiro~Celny strzał
на {}%% чаще ломаете|модули врага~break enemy|modules {}%% more~на {}%% частіше|ламаєте модулі~Module {}%% öfter|beschädigt~modules ennemis|cassés {}%% de plus~rompes módulos|{}%% más~quebra módulos|{}%% a mais~moduły wroga|psujesz o {}%% częściej
Призрак~Ghost~Привид~Geist~Fantôme~Fantasma~Fantasma~Duch
лампочка без задержки;|ушли из обзора:|вас сразу не видно~instant spot lamp;|out of sight means|instantly hidden~лампочка без затримки;|зникли з огляду:|вас одразу не видно~Warnlampe sofort;|außer Sicht:|sofort verborgen~lampe immédiate ;|hors de vue :|aussitôt caché~bombilla al instante;|fuera de vista:|oculto enseguida~lâmpada imediata;|fora de vista:|oculto na hora~żarówka od razu;|poza zasięgiem:|od razu niewidoczny
Последнее безумие~Last madness~Останнє безумство~Letzter Wahn~Ultime folie~Última locura~Última loucura~Ostatnie szaleństwo
Последнее безумие!~Last madness!~Останнє безумство!~Letzter Wahn!~Ultime folie !~¡Última locura!~Última loucura!~Ostatnie szaleństwo!
смертельный урон|оставляет 1 прочность.|Раз за жизнь~fatal damage|leaves you 1 HP.|Once per life~смертельна шкода|залишає 1 міцність.|Раз за життя~tödlicher Schaden|lässt 1 LP.|1x pro Leben~un coup fatal|laisse 1 PV.|1 fois par vie~el daño mortal|deja 1 de vida.|1 vez por vida~dano fatal|deixa 1 de vida.|1 vez por vida~śmiertelny cios|zostawia 1 HP.|Raz na życie
Дуплет~Doublet~Дуплет~Doppelschuss~Doublé~Doblete~Tiro duplo~Dublet
2 снаряда за выстрел,|каждый по 75%% урона~2 shells per shot,|75%% damage each~2 снаряди за постріл,|кожен по 75%% шкоди~2 Granaten pro Schuss,|je 75%% Schaden~2 obus par tir,|75%% de dégâts chacun~2 proyectiles,|75%% de daño cada uno~2 projéteis,|75%% de dano cada~2 pociski na strzał,|po 75%% obrażeń
Инферно~Inferno~Інферно~Inferno~Inferno~Infierno~Inferno~Inferno
взрывной снаряд|с двойным уроном.|Раз в 40 секунд~explosive shell,|double damage.|Every 40 seconds~вибуховий снаряд|з подвійною шкодою.|Раз на 40 секунд~Sprenggranate,|doppelter Schaden.|Alle 40 Sekunden~obus explosif,|dégâts doublés.|Toutes les 40 s~proyectil explosivo,|daño doble.|Cada 40 segundos~projétil explosivo,|dano dobrado.|A cada 40 s~pocisk wybuchowy,|podwójne obrażenia.|Co 40 sekund
взрыв~blast~вибух~Explosion~explosion~explosión~explosão~wybuch
Титан~Titan~Титан~Titan~Titan~Titán~Titã~Tytan
+40%% к прочности~+40%% HP~+40%% до міцності~+40%% LP~+40%% de PV~+40%% de vida~+40%% de vida~+40%% wytrzymałości
Берсерк~Berserk~Берсерк~Berserker~Berserker~Berserker~Berserker~Berserk
перезарядка|быстрее на 30%%~reload|30%% faster~перезаряджання|швидше на 30%%~Nachladen|30%% schneller~recharge|30%% plus rapide~recarga|30%% más rápida~recarga|30%% mais rápida~ładowanie|szybsze o 30%%
Шрапнель~Shrapnel~Шрапнель~Schrapnell~Shrapnel~Metralla~Estilhaços~Szrapnel
каждый снаряд|взрывается и ранит|всех вокруг~every shell|explodes and hurts|all around~кожен снаряд|вибухає і ранить|усіх навколо~jede Granate|explodiert und trifft|alles im Umkreis~chaque obus|explose et blesse|tout autour~cada proyectil|explota y daña|alrededor~cada projétil|explode e fere|ao redor~każdy pocisk|wybucha i rani|wszystkich obok
Жнец~Reaper~Жнець~Schnitter~Faucheur~Segador~Ceifador~Żniwiarz
уничтожив танк,|восстанавливаете|всю прочность~destroying a tank|restores all|your HP~знищивши танк,|відновлюєте|всю міцність~ein Abschuss|stellt alle LP|wieder her~détruire un char|rend tous|les PV~destruir un carro|restaura toda|la vida~destruir um tanque|restaura toda|a vida~zniszczenie czołgu|odnawia całe|zdrowie
РЫВОК~DASH~РИВОК~SPURT~SPRINT~ACELERÓN~ARRANCO~ZRYW
ШКВАЛ~RAPID~ШКВАЛ~SALVE~RAFALE~RÁFAGA~RAJADA~SALWA
ДЫМ~SMOKE~ДИМ~NEBEL~FUMÉE~HUMO~FUMAÇA~DYM
МИНА~MINE~МІНА~MINE~MINE~MINA~MINA~MINA
ЩИТ~SHIELD~ЩИТ~SCHILD~BOUCLIER~ESCUDO~ESCUDO~TARCZA
АРТУДАР~ARTY~АРТУДАР~ARTILLERIE~FRAPPE~ARTILLERÍA~ARTILHARIA~NALOT
РЕМОНТ~REPAIR~РЕМОНТ~REPARATUR~RÉPAR.~REPARAR~REPARO~NAPRAWA
РЕМ~FIX~РЕМ~REP~RÉP~REP~REP~NAPR
АПТ~MED~АПТ~MED~SOIN~BOTIQ~KIT~APT
ФОРС~BOOST~ФОРС~TURBO~BOOST~TURBO~TURBO~BOOST
АДР~ADR~АДР~ADR~ADR~ADR~ADR~ADR
+35%% скорости на 8 секунд~+35%% speed for 8 seconds~+35%% швидкості на 8 секунд~+35%% Tempo für 8 Sekunden~+35%% de vitesse 8 s~+35%% de velocidad 8 s~+35%% de velocidade 8 s~+35%% prędkości na 8 s
Адреналин~Adrenaline~Адреналін~Adrenalin~Adrénaline~Adrenalina~Adrenalina~Adrenalina
перезарядка быстрее на 30%% на 8 секунд~30%% faster reload for 8 s~перезаряджання швидше на 30%% на 8 с~8 s lang 30%% schneller laden~recharge 30%% plus rapide 8 s~recarga 30%% más rápida 8 s~recarga 30%% mais rápida 8 s~ładowanie o 30%% szybsze 8 s
Доппаёк~Extra rations~Додатковий пайок~Zusatzration~Ration bonus~Ración extra~Ração extra~Dodatkowa racja
весь бой: скорость, обзор и заряжание +6%%~all battle: speed, view, reload +6%%~весь бій: швидкість, огляд, заряджання +6%%~ganzes Gefecht: Tempo, Sicht, Laden +6%%~tout le combat : +6%% partout~toda la batalla: +6%% en todo~a batalha toda: +6%% em tudo~cała bitwa: +6%% do wszystkiego
фугас~HE~фугас~HE~HE~HE~HE~HE
Орудие сломано!~Gun destroyed!~Гармату зламано!~Kanone zerstört!~Canon détruit !~¡Cañón destruido!~Canhão destruído!~Działo zniszczone!
Башня сломана!~Turret destroyed!~Башту зламано!~Turm zerstört!~Tourelle détruite !~¡Torreta destruida!~Torre destruída!~Wieża zniszczona!
Двигатель сломан!~Engine destroyed!~Двигун зламано!~Motor zerstört!~Moteur détruit !~¡Motor destruido!~Motor destruído!~Silnik zniszczony!
Гусеница сбита!~Track broken!~Гусеницю збито!~Kette gerissen!~Chenille cassée !~¡Oruga rota!~Lagarta quebrada!~Gąsienica zerwana!
Взрыв боеукладки!~Ammo rack explosion!~Вибух боєукладки!~Munitionslager explodiert!~Explosion des munitions !~¡Explosión de munición!~Explosão da munição!~Wybuch amunicji!
Командир выбыл!~Commander is out!~Командир вибув!~Kommandant ausgefallen!~Chef de char hors jeu !~¡Comandante fuera!~Comandante fora!~Dowódca wyłączony!
Наводчик выбыл!~Gunner is out!~Навідник вибув!~Richtschütze ausgefallen!~Tireur hors jeu !~¡Artillero fuera!~Artilheiro fora!~Celowniczy wyłączony!
Мехвод выбыл!~Driver is out!~Мехвод вибув!~Fahrer ausgefallen!~Pilote hors jeu !~¡Conductor fuera!~Motorista fora!~Kierowca wyłączony!
Заряжающий выбыл!~Loader is out!~Заряджаючий вибув!~Ladeschütze ausgefallen!~Chargeur hors jeu !~¡Cargador fuera!~Municiador fora!~Ładowniczy wyłączony!
Орудие повреждено~Gun damaged~Гармату пошкоджено~Kanone beschädigt~Canon endommagé~Cañón dañado~Canhão danificado~Działo uszkodzone
Башня повреждена~Turret damaged~Башту пошкоджено~Turm beschädigt~Tourelle endommagée~Torreta dañada~Torre danificada~Wieża uszkodzona
Двигатель повреждён~Engine damaged~Двигун пошкоджено~Motor beschädigt~Moteur endommagé~Motor dañado~Motor danificado~Silnik uszkodzony
Гусеница повреждена~Track damaged~Гусеницю пошкоджено~Kette beschädigt~Chenille endommagée~Oruga dañada~Lagarta danificada~Gąsienica uszkodzona
Боеукладка повреждена~Ammo rack damaged~Боєукладку пошкоджено~Munitionslager beschädigt~Râtelier endommagé~Munición dañada~Munição danificada~Amunicja uszkodzona
Командир ранен~Commander wounded~Командира поранено~Kommandant verwundet~Chef de char blessé~Comandante herido~Comandante ferido~Dowódca ranny
Наводчик ранен~Gunner wounded~Навідника поранено~Richtschütze verwundet~Tireur blessé~Artillero herido~Artilheiro ferido~Celowniczy ranny
Мехвод ранен~Driver wounded~Мехвода поранено~Fahrer verwundet~Pilote blessé~Conductor herido~Motorista ferido~Kierowca ranny
Заряжающий ранен~Loader wounded~Заряджаючого поранено~Ladeschütze verwundet~Chargeur blessé~Cargador herido~Municiador ferido~Ładowniczy ranny
танки~tanks~танки~Panzer~chars~carros~tanques~czołgi
Колосс~Colossus~Колос~Koloss~Colosse~Coloso~Colosso~Kolos
КОЛОСС~COLOSSUS~КОЛОС~KOLOSS~COLOSSE~COLOSO~COLOSSO~KOLOS
босс~boss~бос~Boss~boss~jefe~chefe~boss
Сыграйте 1 бой~Play 1 battle~Зіграйте 1 бій~Spiele 1 Gefecht~Jouez 1 combat~Juega 1 batalla~Jogue 1 batalha~Rozegraj 1 bitwę
Сыграйте 3 боя~Play 3 battles~Зіграйте 3 бої~Spiele 3 Gefechte~Jouez 3 combats~Juega 3 batallas~Jogue 3 batalhas~Rozegraj 3 bitwy
Сыграйте 5 боёв~Play 5 battles~Зіграйте 5 боїв~Spiele 5 Gefechte~Jouez 5 combats~Juega 5 batallas~Jogue 5 batalhas~Rozegraj 5 bitew
Победите 1 раз~Win once~Переможіть 1 раз~Siege 1-mal~Gagnez 1 fois~Gana 1 vez~Vença 1 vez~Wygraj 1 raz
Победите 2 раза~Win twice~Переможіть 2 рази~Siege 2-mal~Gagnez 2 fois~Gana 2 veces~Vença 2 vezes~Wygraj 2 razy
Победите 3 раза~Win 3 times~Переможіть 3 рази~Siege 3-mal~Gagnez 3 fois~Gana 3 veces~Vença 3 vezes~Wygraj 3 razy
Победите 10 раз~Win 10 times~Переможіть 10 разів~Siege 10-mal~Gagnez 10 fois~Gana 10 veces~Vença 10 vezes~Wygraj 10 razy
Победите 50 раз~Win 50 times~Переможіть 50 разів~Siege 50-mal~Gagnez 50 fois~Gana 50 veces~Vença 50 vezes~Wygraj 50 razy
Нанесите 1000 урона~Deal 1000 damage~Завдайте 1000 шкоди~Verursache 1000 Schaden~Infligez 1000 dégâts~Causa 1000 de daño~Cause 1000 de dano~Zadaj 1000 obrażeń
Нанесите 4000 урона~Deal 4000 damage~Завдайте 4000 шкоди~Verursache 4000 Schaden~Infligez 4000 dégâts~Causa 4000 de daño~Cause 4000 de dano~Zadaj 4000 obrażeń
Уничтожьте 1 танк~Destroy 1 tank~Знищте 1 танк~Zerstöre 1 Panzer~Détruisez 1 char~Destruye 1 carro~Destrua 1 tanque~Zniszcz 1 czołg
Уничтожьте 4 танка~Destroy 4 tanks~Знищте 4 танки~Zerstöre 4 Panzer~Détruisez 4 chars~Destruye 4 carros~Destrua 4 tanques~Zniszcz 4 czołgi
Засветите 2 танка~Spot 2 tanks~Виявіть 2 танки~Kläre 2 Panzer auf~Repérez 2 chars~Detecta 2 carros~Detecte 2 tanques~Wykryj 2 czołgi
Засветите 4 танка~Spot 4 tanks~Виявіть 4 танки~Kläre 4 Panzer auf~Repérez 4 chars~Detecta 4 carros~Detecte 4 tanques~Wykryj 4 czołgi
Попадите 5 раз~Hit 5 times~Влучте 5 разів~Triff 5-mal~Touchez 5 fois~Acierta 5 veces~Acerte 5 vezes~Traf 5 razy
Попадите 20 раз~Hit 20 times~Влучте 20 разів~Triff 20-mal~Touchez 20 fois~Acierta 20 veces~Acerte 20 vezes~Traf 20 razy
Пробейте броню 10 раз~Penetrate 10 times~Пробийте броню 10 разів~Durchschlage 10-mal~Percez 10 fois~Perfora 10 veces~Perfure 10 vezes~Przebij pancerz 10 razy
Пробейте 15 раз~Penetrate 15 times~Пробийте 15 разів~Durchschlage 15-mal~Percez 15 fois~Perfora 15 veces~Perfure 15 vezes~Przebij 15 razy
Заработайте 600 опыта~Earn 600 XP~Заробіть 600 досвіду~Sammle 600 EP~Gagnez 600 XP~Gana 600 de XP~Ganhe 600 de XP~Zdobądź 600 PD
Заработайте 2000 опыта~Earn 2000 XP~Заробіть 2000 досвіду~Sammle 2000 EP~Gagnez 2000 XP~Gana 2000 de XP~Ganhe 2000 de XP~Zdobądź 2000 PD
Отбейте бронёй 500~Block 500 damage~Відбийте бронею 500~Blocke 500 Schaden~Bloquez 500 dégâts~Bloquea 500 de daño~Bloqueie 500 de dano~Zablokuj 500 obrażeń
Большой сундук~Big chest~Велика скриня~Große Kiste~Grand coffre~Cofre grande~Baú grande~Duża skrzynia
Сундук~Chest~Скриня~Kiste~Coffre~Cofre~Baú~Skrzynia
%d своб. опыта~%d free XP~%d вільного досвіду~%d freie EP~%d XP libre~%d de XP libre~%d de XP livre~%d wolnego PD
%d золота~%d gold~%d золота~%d Gold~%d or~%d de oro~%d de ouro~%d złota
%d серебра~%d silver~%d срібла~%d Silber~%d argent~%d de plata~%d de prata~%d srebra
%s уже есть: +%d золота~%s already owned: +%d gold~%s вже є: +%d золота~%s schon vorhanden: +%d Gold~%s déjà possédé : +%d or~%s ya lo tienes: +%d oro~%s já é seu: +%d ouro~%s już masz: +%d złota
+%d золота~+%d gold~+%d золота~+%d Gold~+%d or~+%d de oro~+%d de ouro~+%d złota
+%d серебра~+%d silver~+%d срібла~+%d Silber~+%d argent~+%d de plata~+%d de prata~+%d srebra
ТАНК: %s (%s)!~TANK: %s (%s)!~ТАНК: %s (%s)!~PANZER: %s (%s)!~CHAR : %s (%s) !~CARRO: %s (%s)!~TANQUE: %s (%s)!~CZOŁG: %s (%s)!
Новобранец~Recruit~Новобранець~Rekrut~Recrue~Recluta~Recruta~Rekrut
Звезда~Star~Зірка~Stern~Étoile~Estrella~Estrela~Gwiazda
Щит~Shield~Щит~Schild~Bouclier~Escudo~Escudo~Tarcza
Волк~Wolf~Вовк~Wolf~Loup~Lobo~Lobo~Wilk
Лис~Fox~Лис~Fuchs~Renard~Zorro~Raposa~Lis
Медведь~Bear~Ведмідь~Bär~Ours~Oso~Urso~Niedźwiedź
Кот~Cat~Кіт~Katze~Chat~Gato~Gato~Kot
Сова~Owl~Сова~Eule~Chouette~Búho~Coruja~Sowa
Череп~Skull~Череп~Schädel~Crâne~Calavera~Caveira~Czaszka
Пламя~Flame~Полум'я~Flamme~Flamme~Llama~Chama~Płomień
Молния~Lightning~Блискавка~Blitz~Éclair~Rayo~Raio~Błyskawica
Снежинка~Snowflake~Сніжинка~Schneeflocke~Flocon~Copo de nieve~Floco de neve~Śnieżynka
Корона~Crown~Корона~Krone~Couronne~Corona~Coroa~Korona
Мишень~Target~Мішень~Zielscheibe~Cible~Diana~Alvo~Tarcza strzelecka
Ракета~Rocket~Ракета~Rakete~Fusée~Cohete~Foguete~Rakieta
Охотник~Hunter~Мисливець~Jäger~Chasseur~Cazador~Caçador~Łowca
Зима~Winter~Зима~Winter~Hiver~Invierno~Inverno~Zima
Закат~Sunset~Захід сонця~Abendrot~Crépuscule~Atardecer~Pôr do sol~Zachód słońca
Ночь~Night~Ніч~Nacht~Nuit~Noche~Noite~Noc
Пустыня~Desert~Пустеля~Wüste~Désert~Desierto~Deserto~Pustynia
Лес~Forest~Ліс~Wald~Forêt~Bosque~Floresta~Las
Пожар~Wildfire~Пожежа~Großbrand~Incendie~Incendio~Incêndio~Pożar
Сияние~Aurora~Сяйво~Polarlicht~Aurore~Aurora~Aurora~Zorza
Весна~Spring~Весна~Frühling~Printemps~Primavera~Primavera~Wiosna
Космос~Space~Космос~Weltraum~Espace~Espacio~Espaço~Kosmos
Золото~Gold~Золото~Gold~Or~Oro~Ouro~Złoto
Все танки уже есть: +50000 серебра~All tanks owned: +50000 silver~Усі танки вже є: +50000 срібла~Alle Panzer vorhanden: +50000 Silber~Tous les chars : +50000 argent~Tienes todo: +50000 plata~Já tem todos: +50000 prata~Masz wszystkie: +50000 srebra
Аватарка~Avatar~Аватарка~Avatar~Avatar~Avatar~Avatar~Awatar
Фон профиля~Profile background~Тло профілю~Profilhintergrund~Fond de profil~Fondo de perfil~Fundo do perfil~Tło profilu
Окраска~Paint~Фарбування~Anstrich~Peinture~Pintura~Pintura~Malowanie
+%d свободного опыта~+%d free XP~+%d вільного досвіду~+%d freie EP~+%d XP libre~+%d de XP libre~+%d de XP livre~+%d wolnego PD
+%d опыта на %s~+%d XP for %s~+%d досвіду на %s~+%d EP für %s~+%d XP pour %s~+%d de XP para %s~+%d de XP para %s~+%d PD dla %s
Штатный~Standard~Штатний~Standard~Standard~Estándar~Padrão~Standardowy
Песчаный~Sand~Піщаний~Sand~Sable~Arena~Areia~Piaskowy
Зимний~Winter~Зимовий~Winter~Hiver~Invierno~Inverno~Zimowy
Ночной~Night~Нічний~Nacht~Nuit~Nocturno~Noturno~Nocny
Алый~Crimson~Багряний~Karmesin~Écarlate~Carmesí~Carmesim~Szkarłatny
Золотой~Golden~Золотий~Golden~Doré~Dorado~Dourado~Złoty
Захват~Capture~Захоплення~Eroberung~Capture~Captura~Captura~Przejęcie
Удержите центр или уничтожьте всех. 5 на 5~Hold the center or destroy all. 5 vs 5~Утримайте центр або знищте всіх. 5 на 5~Haltet die Mitte oder zerstört alle. 5 gg. 5~Tenez le centre ou détruisez tout. 5c5~Mantén el centro o destruye todo. 5v5~Segure o centro ou destrua todos. 5x5~Utrzymaj środek lub zniszcz wszystkich. 5 na 5
Командный бой~Team battle~Командний бій~Teamgefecht~Combat d'équipe~Batalla en equipo~Batalha em equipe~Bitwa drużynowa
Танки возрождаются. Первые 12 побед~Tanks respawn. First to 12 kills~Танки відроджуються. Перші 12 перемог~Panzer steigen wieder ein. Ziel: 12~Les chars reviennent. Premier à 12~Hay reaparición. Primero en 12~Há renascimento. Primeiro a 12~Czołgi wracają. Do 12 zwycięstw
Каждый за себя~Free for all~Кожен за себе~Jeder gegen jeden~Chacun pour soi~Todos contra todos~Todos contra todos~Każdy na każdego
Восемь танков. Первый до 6 побед~Eight tanks. First to 6 kills~Вісім танків. Перший до 6 перемог~Acht Panzer. Wer zuerst 6 hat~Huit chars. Premier à 6~Ocho carros. Primero en 6~Oito tanques. Primeiro a 6~Osiem czołgów. Do 6 zwycięstw
Выживание~Survival~Виживання~Überleben~Survie~Supervivencia~Sobrevivência~Przetrwanie
Вы~You~Ви~Du~Vous~Tú~Você~Ty
Втроём против 8 волн врагов~Three of you against 8 waves~Утрьох проти 8 хвиль ворогів~Zu dritt gegen 8 Wellen~À trois contre 8 vagues~Tres contra 8 oleadas~Três contra 8 ondas~Trzech na 8 fal wrogów
Босс~Boss~Бос~Boss~Boss~Jefe~Chefe~Boss
Ваш отряд против Колосса~Your squad against the Colossus~Ваш загін проти Колоса~Dein Trupp gegen den Koloss~Votre escouade contre le Colosse~Tu escuadrón contra el Coloso~Seu esquadrão contra o Colosso~Twój oddział przeciw Kolosowi
3 жизни, капли крови и усиления. 5 на 5~3 lives, blood drops and perks. 5 vs 5~3 життя, краплі крові й підсилення. 5 на 5~3 Leben, Blutstropfen, Boni. 5 gg. 5~3 vies, gouttes de sang, bonus. 5c5~3 vidas, gotas de sangre y mejoras. 5v5~3 vidas, gotas de sangue e bônus. 5x5~3 życia, krople krwi i bonusy. 5 na 5
Овраг~Ravine~Яр~Schlucht~Ravin~Barranco~Ravina~Wąwóz
Пески~Sands~Піски~Sande~Sables~Arenas~Areias~Piaski
Стужа~Frost~Холоднеча~Frost~Gel~Helada~Geada~Mróz
Руины~Ruins~Руїни~Ruinen~Ruines~Ruinas~Ruínas~Ruiny
Боевое крещение~Baptism of fire~Бойове хрещення~Feuertaufe~Baptême du feu~Bautismo de fuego~Batismo de fogo~Chrzest bojowy
Уничтожьте первый танк~Destroy your first tank~Знищте перший танк~Zerstöre den ersten Panzer~Détruisez votre premier char~Destruye tu primer carro~Destrua o primeiro tanque~Zniszcz pierwszy czołg
Уничтожьте 25 танков~Destroy 25 tanks~Знищте 25 танків~Zerstöre 25 Panzer~Détruisez 25 chars~Destruye 25 carros~Destrua 25 tanques~Zniszcz 25 czołgów
Гроза полигона~Terror of the range~Гроза полігону~Schrecken des Feldes~Terreur du terrain~Terror del campo~Terror do campo~Postrach poligonu
Уничтожьте 150 танков~Destroy 150 tanks~Знищте 150 танків~Zerstöre 150 Panzer~Détruisez 150 chars~Destruye 150 carros~Destrua 150 tanques~Zniszcz 150 czołgów
Бывалый~Veteran~Бувалий~Veteran~Vétéran~Veterano~Veterano~Weteran
Легенда~Legend~Легенда~Legende~Légende~Leyenda~Lenda~Legenda
Крупный калибр~Big caliber~Великий калібр~Großkaliber~Gros calibre~Gran calibre~Grosso calibre~Wielki kaliber
4000 урона за бой~4000 damage in a battle~4000 шкоди за бій~4000 Schaden in einem Gefecht~4000 dégâts en un combat~4000 de daño en una batalla~4000 de dano numa batalha~4000 obrażeń w bitwie
Ас~Ace~Ас~Ass~As~As~Ás~As
5 танков за один бой~5 tanks in one battle~5 танків за один бій~5 Panzer in einem Gefecht~5 chars en un combat~5 carros en una batalla~5 tanques numa batalha~5 czołgów w jednej bitwie
Скользкий угол~Slippery angle~Слизький кут~Glatter Winkel~Angle glissant~Ángulo resbaladizo~Ângulo liso~Śliski kąt
Получите 20 рикошетов~Get 20 ricochets~Отримайте 20 рикошетів~Erlebe 20 Abpraller~Subissez 20 ricochets~Consigue 20 rebotes~Consiga 20 ricochetes~Zalicz 20 rykoszetów
Несгибаемый~Unbending~Незламний~Unbeugsam~Inflexible~Inquebrantable~Inabalável~Niezłomny
Дойдите до 6-й волны~Reach wave 6~Дійдіть до 6-ї хвилі~Erreiche Welle 6~Atteignez la vague 6~Llega a la oleada 6~Chegue à onda 6~Dojdź do 6. fali
Великаноборец~Giant slayer~Велетнеборець~Riesentöter~Tueur de géants~Matagigantes~Mata-gigantes~Pogromca olbrzymów
Победите Колосса~Defeat the Colossus~Переможіть Колоса~Besiege den Koloss~Vainquez le Colosse~Vence al Coloso~Vença o Colosso~Pokonaj Kolosa
Вершина ветки~Top of the line~Вершина гілки~Spitze des Zweigs~Sommet de la branche~Cima de la rama~Topo da linha~Szczyt gałęzi
Купите танк X уровня~Buy a tier X tank~Купіть танк X рівня~Kaufe einen Panzer der Stufe X~Achetez un char de rang X~Compra un carro de nivel X~Compre um tanque nível X~Kup czołg X poziomu
ОБЫЧНЫЙ~NORMAL~ЗВИЧАЙНИЙ~NORMAL~NORMAL~NORMAL~NORMAL~ZWYKŁY
БРОНЕБОЙ~ARMOR-PIERCING~БРОНЕБІЙНИЙ~PANZERBRECHEND~PERFORANT~PERFORANTE~PERFURANTE~PRZECIWPANCERNY
ФУГАС~EXPLOSIVE~ФУГАС~SPRENG~EXPLOSIF~EXPLOSIVO~EXPLOSIVO~ODŁAMKOWY
да~on~так~an~oui~sí~sim~tak
нет~off~ні~aus~non~no~não~nie
снят~removed~знято~ausgebaut~retiré~quitado~removido~zdjęty
есть~owned~є~vorhanden~acquis~tienes~seu~masz
Имя~Name~Ім'я~Name~Nom~Nombre~Nome~Nazwa
Имя: от 2 до 14 символов~Name: 2 to 14 characters~Ім'я: від 2 до 14 символів~Name: 2 bis 14 Zeichen~Nom : de 2 à 14 caractères~Nombre: de 2 a 14 caracteres~Nome: de 2 a 14 caracteres~Nazwa: od 2 do 14 znaków
Такое имя уже занято~That name is taken~Таке ім'я вже зайняте~Name bereits vergeben~Ce nom est déjà pris~Ese nombre ya existe~Esse nome já existe~Ta nazwa jest zajęta
Пароль~Password~Пароль~Passwort~Mot de passe~Contraseña~Senha~Hasło
Пароль: минимум 4 символа~Password: at least 4 characters~Пароль: щонайменше 4 символи~Passwort: mind. 4 Zeichen~Mot de passe : 4 caractères min.~Contraseña: mínimo 4 caracteres~Senha: mínimo 4 caracteres~Hasło: co najmniej 4 znaki
Пароли не совпадают~Passwords do not match~Паролі не збігаються~Passwörter stimmen nicht überein~Les mots de passe diffèrent~Las contraseñas no coinciden~As senhas não coincidem~Hasła się różnią
Не удалось записать файл. Проверьте доступ к памяти~Could not write file. Check storage access~Не вдалося записати файл. Перевірте доступ~Datei nicht gespeichert. Speicherzugriff prüfen~Écriture impossible. Vérifiez le stockage~No se pudo guardar. Revisa el almacenamiento~Falha ao gravar. Verifique o armazenamento~Nie zapisano pliku. Sprawdź dostęp do pamięci
Не удалось записать файл~Could not write file~Не вдалося записати файл~Datei nicht gespeichert~Écriture impossible~No se pudo guardar~Falha ao gravar~Nie zapisano pliku
Неверный пароль~Wrong password~Неправильний пароль~Falsches Passwort~Mot de passe incorrect~Contraseña incorrecta~Senha incorreta~Błędne hasło
Старый пароль неверен~Old password is wrong~Старий пароль неправильний~Altes Passwort falsch~Ancien mot de passe incorrect~La contraseña anterior no es correcta~Senha antiga incorreta~Stare hasło jest błędne
Старый~Old~Старий~Alt~Ancien~Anterior~Antiga~Stare
для переноса на другой телефон~to move to another phone~для перенесення на інший телефон~für den Umzug auf ein anderes Handy~pour changer de téléphone~para pasar a otro teléfono~para levar a outro celular~do przeniesienia na inny telefon
Орудие сломано, стрелять нельзя~Gun destroyed, cannot fire~Гармату зламано, стріляти не можна~Kanone zerstört, Feuern unmöglich~Canon détruit, tir impossible~Cañón roto, no puedes disparar~Canhão quebrado, sem tiro~Działo zniszczone, nie można strzelać
Боезапас~Ammo~Боєзапас~Munition~Munitions~Munición~Munição~Amunicja
Боезапас пуст: подвезли обычные снаряды~Out of ammo: standard shells delivered~Боєзапас порожній: підвезли звичайні~Munition leer: Standardgranaten geliefert~À sec : obus standard livrés~Sin munición: llegaron proyectiles normales~Sem munição: chegaram projéteis comuns~Brak amunicji: dowieziono zwykłe pociski
выбран~selected~обрано~gewählt~choisi~elegido~escolhido~wybrany
Получено~Received~Отримано~Erhalten~Obtenu~Obtenido~Recebido~Otrzymano
Артудар: врага не видно~Arty: no enemy in sight~Артудар: ворога не видно~Artillerie: kein Gegner in Sicht~Frappe : aucun ennemi visible~Artillería: no hay enemigos~Artilharia: nenhum inimigo~Nalot: nie widać wroga
Вы уничтожили~You destroyed~Ви знищили~Du hast zerstört~Vous avez détruit~Destruiste~Você destruiu~Zniszczyłeś
%s уничтожил~%s destroyed~%s знищив~%s hat zerstört~%s a détruit~%s destruyó~%s destruiu~%s zniszczył
ваш танк~your tank~ваш танк~deinen Panzer~votre char~tu carro~seu tanque~twój czołg
Ваш танк~Your tank~Ваш танк~Dein Panzer~Votre char~Tu carro~Seu tanque~Twój czołg
Рикошет!~Ricochet!~Рикошет!~Abpraller!~Ricochet !~¡Rebote!~Ricochete!~Rykoszet!
в корму!~rear!~в корму!~ins Heck!~à l'arrière !~¡por detrás!~na traseira!~w tył!
Не пробил!~No penetration!~Не пробив!~Kein Durchschlag!~Pas percé !~¡No penetra!~Não perfurou!~Nie przebił!
Модули отремонтированы~Modules repaired~Модулі відремонтовано~Module repariert~Modules réparés~Módulos reparados~Módulos consertados~Moduły naprawione
Все модули целы~All modules are fine~Усі модулі цілі~Alle Module intakt~Modules intacts~Módulos intactos~Módulos intactos~Moduły sprawne
Экипаж в строю~Crew back in action~Екіпаж у строю~Besatzung einsatzbereit~Équipage rétabli~Tripulación lista~Tripulação pronta~Załoga w gotowości
Экипаж цел~Crew is fine~Екіпаж цілий~Besatzung unverletzt~Équipage indemne~Tripulación ilesa~Tripulação ilesa~Załoga cała
Модули~Modules~Модулі~Module~Modules~Módulos~Módulos~Moduły
Экипаж~Crew~Екіпаж~Besatzung~Équipage~Tripulación~Tripulação~Załoga
Волна %d из 8~Wave %d of 8~Хвиля %d з 8~Welle %d von 8~Vague %d sur 8~Oleada %d de 8~Onda %d de 8~Fala %d z 8
Все танки уничтожены~All tanks destroyed~Усі танки знищено~Alle Panzer zerstört~Tous les chars détruits~Todos los carros destruidos~Todos os tanques destruídos~Wszystkie czołgi zniszczone
Все враги уничтожены~All enemies destroyed~Усіх ворогів знищено~Alle Gegner zerstört~Tous les ennemis détruits~Todos los enemigos destruidos~Todos os inimigos destruídos~Wszyscy wrogowie zniszczeni
Ваша команда уничтожена~Your team was destroyed~Вашу команду знищено~Dein Team wurde zerstört~Votre équipe est détruite~Tu equipo fue destruido~Sua equipe foi destruída~Twoja drużyna zniszczona
Центр захвачен~Center captured~Центр захоплено~Mitte erobert~Centre capturé~Centro capturado~Centro capturado~Środek przejęty
Враг захватил центр~The enemy captured the center~Ворог захопив центр~Gegner hat die Mitte erobert~L'ennemi a pris le centre~El enemigo tomó el centro~O inimigo tomou o centro~Wróg przejął środek
Время вышло~Time is up~Час вийшов~Zeit abgelaufen~Temps écoulé~Se acabó el tiempo~Tempo esgotado~Czas minął
Жизней осталось поровну: %d~Lives left are equal: %d~Життів порівну: %d~Gleich viele Leben: %d~Vies à égalité : %d~Vidas igualadas: %d~Vidas empatadas: %d~Po równo żyć: %d
Жизней осталось: %d против %d~Lives left: %d vs %d~Життів залишилось: %d проти %d~Leben übrig: %d gegen %d~Vies restantes : %d contre %d~Vidas: %d contra %d~Vidas: %d contra %d~Pozostałe życia: %d do %d
Счёт %d : %d~Score %d : %d~Рахунок %d : %d~Stand %d : %d~Score %d : %d~Marcador %d : %d~Placar %d : %d~Wynik %d : %d
Ваши победы: %d, у соперника: %d~Your kills: %d, rival: %d~Ваші перемоги: %d, у суперника: %d~Deine Abschüsse: %d, Rivale: %d~Vous : %d, rival : %d~Tú: %d, rival: %d~Você: %d, rival: %d~Twoje: %d, rywala: %d
Вы продержались до волны %d~You held until wave %d~Ви протрималися до хвилі %d~Du hast bis Welle %d gehalten~Vous avez tenu jusqu'à la vague %d~Aguantaste hasta la oleada %d~Você resistiu até a onda %d~Przetrwałeś do fali %d
Все 8 волн отбиты~All 8 waves repelled~Усі 8 хвиль відбито~Alle 8 Wellen abgewehrt~Les 8 vagues repoussées~Las 8 oleadas rechazadas~As 8 ondas repelidas~Wszystkie 8 fal odparte
Колосс повержен~The Colossus is down~Колоса повалено~Der Koloss ist besiegt~Le Colosse est vaincu~El Coloso ha caído~O Colosso caiu~Kolos pokonany
Отряд уничтожен~Squad destroyed~Загін знищено~Trupp vernichtet~Escouade détruite~Escuadrón destruido~Esquadrão destruído~Oddział zniszczony
Колосс выстоял~The Colossus survived~Колос вистояв~Der Koloss hat überlebt~Le Colosse a tenu~El Coloso resistió~O Colosso resistiu~Kolos przetrwał
победа~victory~перемога~Sieg~victoire~victoria~vitória~zwycięstwo
поражение~defeat~поразка~Niederlage~défaite~derrota~derrota~porażka
ничья~draw~нічия~Unentschieden~égalité~empate~empate~remis
%s: +%d серебра и %d золота~%s: +%d silver and %d gold~%s: +%d срібла та %d золота~%s: +%d Silber und %d Gold~%s : +%d argent et %d or~%s: +%d plata y %d oro~%s: +%d prata e %d ouro~%s: +%d srebra i %d złota
Вы %d   %s   Лидер %d~You %d   %s   Leader %d~Ви %d   %s   Лідер %d~Du %d   %s   Führender %d~Vous %d   %s   Leader %d~Tú %d   %s   Líder %d~Você %d   %s   Líder %d~Ty %d   %s   Lider %d
Волна %d/8   врагов: %d~Wave %d/8   enemies: %d~Хвиля %d/8   ворогів: %d~Welle %d/8   Gegner: %d~Vague %d/8   ennemis : %d~Oleada %d/8   enemigos: %d~Onda %d/8   inimigos: %d~Fala %d/8   wrogów: %d
Возрождение через %d~Respawn in %d~Відродження через %d~Wiedereinstieg in %d~Retour dans %d~Reapareces en %d~Renasce em %d~Odrodzenie za %d
%s   Урон: %d   Уничтожено: %d~%s   Damage: %d   Kills: %d~%s   Шкода: %d   Знищено: %d~%s   Schaden: %d   Abschüsse: %d~%s   Dégâts : %d   Détruits : %d~%s   Daño: %d   Bajas: %d~%s   Dano: %d   Abates: %d~%s   Obrażenia: %d   Zniszczone: %d
Урон~Damage~Шкода~Schaden~Dégâts~Daño~Dano~Obrażenia
Уничтожено~Destroyed~Знищено~Zerstört~Détruits~Destruidos~Destruídos~Zniszczone
км/ч~km/h~км/год~km/h~km/h~km/h~km/h~km/h
видеочип~GPU~відеочип~GPU~GPU~GPU~GPU~GPU
Загрузка...~Loading...~Завантаження...~Lädt...~Chargement...~Cargando...~Carregando...~Wczytywanie...
Уровень игрока %d    Серебро: %d    Золото: %d    Победы: %d из %d~Player level %d    Silver: %d    Gold: %d    Wins: %d of %d~Рівень гравця %d    Срібло: %d    Золото: %d    Перемоги: %d з %d~Spielerstufe %d    Silber: %d    Gold: %d    Siege: %d von %d~Niveau %d    Argent : %d    Or : %d    Victoires : %d sur %d~Nivel %d    Plata: %d    Oro: %d    Victorias: %d de %d~Nível %d    Prata: %d    Ouro: %d    Vitórias: %d de %d~Poziom %d    Srebro: %d    Złoto: %d    Wygrane: %d z %d
Серебро: %d~Silver: %d~Срібло: %d~Silber: %d~Argent : %d~Plata: %d~Prata: %d~Srebro: %d
Золото: %d~Gold: %d~Золото: %d~Gold: %d~Or : %d~Oro: %d~Ouro: %d~Złoto: %d
Победы~Wins~Перемоги~Siege~Victoires~Victorias~Vitórias~Wygrane
%d из %d~%d of %d~%d з %d~%d von %d~%d sur %d~%d de %d~%d de %d~%d z %d
Профиль >~Profile >~Профіль >~Profil >~Profil >~Perfil >~Perfil >~Profil >
В БОЙ!~BATTLE!~У БІЙ!~GEFECHT!~AU COMBAT !~¡A LA BATALLA!~BATALHAR!~DO BOJU!
Ангар и прокачка~Hangar and research~Ангар і прокачка~Garage und Forschung~Hangar et recherche~Hangar e investigación~Hangar e pesquisa~Hangar i badania
прокачка~research~прокачка~Forschung~recherche~investigación~pesquisa~badania
Танки: %d из %d~Tanks: %d of %d~Танки: %d з %d~Panzer: %d von %d~Chars : %d sur %d~Carros: %d de %d~Tanques: %d de %d~Czołgi: %d z %d
Задания~Missions~Завдання~Aufträge~Missions~Misiones~Missões~Zadania
сундуки: %d~chests: %d~скрині: %d~Kisten: %d~coffres : %d~cofres: %d~baús: %d~skrzynie: %d
Батл пасс~Battle pass~Бойовий пропуск~Gefechtspass~Passe de combat~Pase de batalla~Passe de batalha~Karnet bojowy
наград: %d~rewards: %d~нагород: %d~Belohnungen: %d~récompenses : %d~premios: %d~prêmios: %d~nagród: %d
уровень %d~level %d~рівень %d~Stufe %d~niveau %d~nivel %d~nível %d~poziom %d
Награды~Awards~Нагороди~Erfolge~Médailles~Logros~Conquistas~Odznaczenia
Магазин~Shop~Крамниця~Laden~Boutique~Tienda~Loja~Sklep
%s (в бою)~%s (in battle)~%s (у бою)~%s (im Gefecht)~%s (au combat)~%s (en batalla)~%s (em batalha)~%s (w bitwie)
%s, %s, уровень %s~%s, %s, tier %s~%s, %s, рівень %s~%s, %s, Stufe %s~%s, %s, rang %s~%s, %s, nivel %s~%s, %s, nível %s~%s, %s, poziom %s
Настройки~Settings~Налаштування~Optionen~Réglages~Ajustes~Ajustes~Ustawienia
Выход~Exit~Вихід~Beenden~Quitter~Salir~Sair~Wyjście
ПРОКАЧКА~RESEARCH~ПРОКАЧКА~FORSCHUNG~RECHERCHE~INVESTIGACIÓN~PESQUISA~BADANIA
Нижний ряд: премиум (жёлтые) и коллекционные (синие). Листайте пальцем~Bottom row: premium (yellow) and collector (blue). Swipe to scroll~Нижній ряд: преміум (жовті) й колекційні (сині). Гортайте пальцем~Unten: Premium (gelb) und Sammler (blau). Wischen zum Blättern~En bas : premium (jaune) et collection (bleu). Faites glisser~Abajo: premium (amarillo) y colección (azul). Desliza~Embaixo: premium (amarelo) e coleção (azul). Deslize~Dolny rząd: premium (żółte) i kolekcjonerskie (niebieskie). Przesuwaj
элитный~elite~елітний~Elite~élite~élite~elite~elitarny
в ангаре~in garage~в ангарі~in der Garage~au garage~en el hangar~no hangar~w hangarze
купить: %d~buy: %d~купити: %d~kaufen: %d~acheter : %d~comprar: %d~comprar: %d~kup: %d
опыт: %d~XP: %d~досвід: %d~EP: %d~XP : %d~XP: %d~XP: %d~PD: %d
закрыт~locked~закрито~gesperrt~verrouillé~bloqueado~bloqueado~zamknięte
Своб. опыт: %d~Free XP: %d~Вільний досвід: %d~Freie EP: %d~XP libre : %d~XP libre: %d~XP livre: %d~Wolne PD: %d
< Назад~< Back~< Назад~< Zurück~< Retour~< Atrás~< Voltar~< Wstecz
< назад~< back~< назад~< zurück~< retour~< atrás~< voltar~< wstecz
Ветка~Tree~Гілка~Baum~Arbre~Árbol~Árvore~Drzewo
%s: свободка и серебро x%s~%s: free XP and silver x%s~%s: вільний досвід і срібло x%s~%s: freie EP und Silber x%s~%s : XP libre et argent x%s~%s: XP libre y plata x%s~%s: XP livre e prata x%s~%s: wolne PD i srebro x%s
отметка %.2f%%~mark %.2f%%~відмітка %.2f%%~Abzeichen %.2f%%~marque %.2f%%~marca %.2f%%~marca %.2f%%~znak %.2f%%
Опыт танка: %d%s~Tank XP: %d%s~Досвід танка: %d%s~Panzer-EP: %d%s~XP du char : %d%s~XP del carro: %d%s~XP do tanque: %d%s~PD czołgu: %d%s
Оборудование~Equipment~Обладнання~Ausrüstung~Équipement~Equipo~Equipamento~Wyposażenie
Снаряжение~Consumables~Спорядження~Verbrauch~Consommables~Consumibles~Consumíveis~Ekwipunek
Всегда с собой: РЕМ (модули) и АПТ (экипаж)~Always carried: FIX (modules) and MED (crew)~Завжди з собою: РЕМ (модулі) та АПТ (екіпаж)~Immer dabei: REP (Module) und MED (Crew)~Toujours : RÉP (modules) et SOIN (équipage)~Siempre: REP (módulos) y BOTIQ (tripulación)~Sempre: REP (módulos) e KIT (tripulação)~Zawsze: NAPR (moduły) i APT (załoga)
Третий слот на выбор, для всех танков:~Third slot of your choice, for all tanks:~Третій слот на вибір, для всіх танків:~Dritter Platz nach Wahl, für alle Panzer:~3e emplacement au choix, pour tous :~Tercera ranura a elegir, para todos:~Terceiro espaço à escolha, para todos:~Trzeci slot do wyboru, dla wszystkich:
Боезапас: %d из %d~Ammo: %d of %d~Боєзапас: %d з %d~Munition: %d von %d~Munitions : %d sur %d~Munición: %d de %d~Munição: %d de %d~Amunicja: %d z %d
Обычные~Standard~Звичайні~Standard~Standard~Normales~Comuns~Zwykłe
бесплатно~free~безкоштовно~kostenlos~gratuit~gratis~grátis~za darmo
Бронебойные~Armor-piercing~Бронебійні~Panzerbrechend~Perforants~Perforantes~Perfurantes~Przeciwpancerne
%d серебра за выстрел, урон и пробитие выше~%d silver per shot, more damage and penetration~%d срібла за постріл, шкода і пробиття вищі~%d Silber pro Schuss, mehr Schaden und Durchschlag~%d argent par tir, plus de dégâts et de pénétration~%d plata por tiro, más daño y penetración~%d prata por tiro, mais dano e penetração~%d srebra za strzał, większe obrażenia i przebicie
Фугасные~High explosive~Фугасні~Sprenggranaten~Explosifs~Explosivos~Explosivos~Odłamkowe
бесплатно, взрыв; пробивают плохо~free, explodes; weak penetration~безкоштовно, вибух; пробивають погано~kostenlos, Explosion; schwacher Durchschlag~gratuit, explosif ; perce mal~gratis, explota; penetra poco~grátis, explode; perfura pouco~darmowe, wybuch; słabo przebija
%d сер.~%d slv~%d ср.~%d Si.~%d arg.~%d pl.~%d pr.~%d sr.
%d оп.~%d XP~%d дсв.~%d EP~%d XP~%d XP~%d XP~%d PD
Танк уже полностью улучшен~Tank is fully upgraded~Танк уже повністю покращено~Panzer ist voll ausgebaut~Char entièrement amélioré~Carro mejorado al máximo~Tanque totalmente melhorado~Czołg w pełni ulepszony
В свободный~To free XP~У вільний~In freie EP~En XP libre~A XP libre~Para XP livre~Na wolne PD
%d опыта за %d зол.~%d XP for %d gold~%d досвіду за %d зол.~%d EP für %d Gold~%d XP pour %d or~%d XP por %d oro~%d XP por %d ouro~%d PD za %d złota
Прочность~Hit points~Міцність~Lebenspunkte~Points de vie~Vida~Vida~Wytrzymałość
Перезарядка, с~Reload, s~Перезаряджання, с~Nachladen, s~Recharge, s~Recarga, s~Recarga, s~Ładowanie, s
Урон в минуту~Damage per minute~Шкода за хвилину~Schaden pro Minute~Dégâts par minute~Daño por minuto~Dano por minuto~Obrażenia na min.
Броня лба, мм~Front armor, mm~Броня лоба, мм~Frontpanzer, mm~Blindage avant, mm~Blindaje frontal, mm~Blindagem frontal, mm~Pancerz przód, mm
Броня борта, мм~Side armor, mm~Броня борту, мм~Seitenpanzer, mm~Blindage latéral, mm~Blindaje lateral, mm~Blindagem lateral, mm~Pancerz bok, mm
Броня кормы, мм~Rear armor, mm~Броня корми, мм~Heckpanzer, mm~Blindage arrière, mm~Blindaje trasero, mm~Blindagem traseira, mm~Pancerz tył, mm
Пробитие, мм~Penetration, mm~Пробиття, мм~Durchschlag, mm~Pénétration, mm~Penetración, mm~Penetração, mm~Przebicie, mm
таран~ramming~таран~Rammen~bélier~embestida~abalroamento~taranowanie
+%d зол.~+%d gold~+%d зол.~+%d Gold~+%d or~+%d oro~+%d ouro~+%d zł.
+%d сер.~+%d silver~+%d срібла~+%d Silber~+%d argent~+%d plata~+%d prata~+%d sr.
Орудие~Gun~Гармата~Kanone~Canon~Cañón~Canhão~Działo
Башня~Turret~Башта~Turm~Tourelle~Torreta~Torre~Wieża
Двигатель~Engine~Двигун~Motor~Moteur~Motor~Motor~Silnik
Гусеницы~Tracks~Гусениці~Ketten~Chenilles~Orugas~Lagartas~Gąsienice
Боеукладка~Ammo rack~Боєукладка~Munitionslager~Soute~Munición~Paiol~Amunicja
Мехвод~Driver~Мехвод~Fahrer~Pilote~Conductor~Motorista~Kierowca
Пожар! Нажмите ОГН~Fire! Press EXT~Пожежа! Натисніть ВОГ~Feuer! LÖSCH drücken~Incendie ! Appuyez sur EXT~¡Fuego! Pulsa EXT~Fogo! Toque em EXT~Pożar! Naciśnij GAŚ
Пожар!~Fire!~Пожежа!~Feuer!~Incendie !~¡Fuego!~Fogo!~Pożar!
Танк не горит~Tank is not on fire~Танк не горить~Panzer brennt nicht~Le char ne brûle pas~El tanque no arde~O tanque não está em chamas~Czołg się nie pali
Пожар потушен~Fire put out~Пожежу загашено~Feuer gelöscht~Incendie éteint~Fuego apagado~Fogo apagado~Pożar ugaszony
огонь~fire~вогонь~Feuer~feu~fuego~fogo~ogień
ОГН~EXT~ВОГ~LÖSCH~EXT~EXT~EXT~GAŚ
Схема~Layout~Схема~Aufbau~Schéma~Esquema~Esquema~Schemat
перед~front~перед~vorne~avant~frente~frente~przód
Попал по месту — можешь повредить~Hit the spot to damage it~Влучиш у місце — можеш пошкодити~Triff die Stelle, um sie zu beschädigen~Touchez l'endroit pour l'endommager~Acierta el sitio para dañarlo~Acerte o local para danificar~Traf w miejsce, by uszkodzić
Лесной~Woodland~Лісовий~Waldtarn~Forêt~Bosque~Floresta~Leśny
Пустынные пятна~Desert blotches~Пустельні плями~Wüstenflecken~Taches désert~Manchas desierto~Manchas do deserto~Pustynne plamy
Городской~Urban~Міський~Stadttarn~Urbain~Urbano~Urbano~Miejski
Зимние пятна~Winter blotches~Зимові плями~Winterflecken~Taches d'hiver~Manchas de invierno~Manchas de inverno~Zimowe plamy
Тигр~Tiger~Тигр~Tiger~Tigre~Tigre~Tigre~Tygrys
Цифра лес~Digital forest~Піксель ліс~Digital Wald~Pixel forêt~Pixel bosque~Pixel floresta~Piksel las
Цифра море~Digital sea~Піксель море~Digital Meer~Pixel mer~Pixel mar~Pixel mar~Piksel morze
Осколки~Splinter~Уламки~Splittertarn~Éclats~Astillas~Estilhaços~Odłamki
Лава~Lava~Лава~Lava~Lave~Lava~Lava~Lawa
Неон~Neon~Неон~Neon~Néon~Neón~Neon~Neon
Дракон~Dragon~Дракон~Drache~Dragon~Dragón~Dragão~Smok
Орёл~Eagle~Орел~Adler~Aigle~Águila~Águia~Orzeł
Панда~Panda~Панда~Panda~Panda~Panda~Panda~Panda
Акула~Shark~Акула~Hai~Requin~Tiburón~Tubarão~Rekin
Робот~Robot~Робот~Roboter~Robot~Robot~Robô~Robot
Каска~Helmet~Каска~Helm~Casque~Casco~Capacete~Hełm
Якорь~Anchor~Якір~Anker~Ancre~Ancla~Âncora~Kotwica
Клинки~Blades~Клинки~Klingen~Lames~Espadas~Lâminas~Ostrza
Медаль~Medal~Медаль~Medaille~Médaille~Medalla~Medalha~Medal
Клевер~Clover~Конюшина~Klee~Trèfle~Trébol~Trevo~Koniczyna
Солнце~Sun~Сонце~Sonne~Soleil~Sol~Sol~Słońce
Луна~Moon~Місяць~Mond~Lune~Luna~Lua~Księżyc
Ниндзя~Ninja~Ніндзя~Ninja~Ninja~Ninja~Ninja~Ninja
Пришелец~Alien~Прибулець~Alien~Extraterrestre~Alienígena~Alienígena~Kosmita
Планета~Planet~Планета~Planet~Planète~Planeta~Planeta~Planeta
Дождь~Rain~Дощ~Regen~Pluie~Lluvia~Chuva~Deszcz
Светлячки~Fireflies~Світлячки~Glühwürmchen~Lucioles~Luciérnagas~Vaga-lumes~Świetliki
Осень~Autumn~Осінь~Herbst~Automne~Otoño~Outono~Jesień
Гроза~Storm~Гроза~Gewitter~Orage~Tormenta~Tempestade~Burza
Город~City~Місто~Stadt~Ville~Ciudad~Cidade~Miasto
Море~Sea~Море~Meer~Mer~Mar~Mar~Morze
Вулкан~Volcano~Вулкан~Vulkan~Volcan~Volcán~Vulcão~Wulkan
Сакура~Sakura~Сакура~Sakura~Sakura~Sakura~Sakura~Sakura
Рассвет~Sunrise~Світанок~Sonnenaufgang~Aube~Amanecer~Amanhecer~Świt
Марс~Mars~Марс~Mars~Mars~Marte~Marte~Mars
Профиль~Profile~Профіль~Profil~Profil~Perfil~Perfil~Profil
Танки~Tanks~Танки~Panzer~Chars~Tanques~Tanques~Czołgi
Реплеи~Replays~Реплеї~Replays~Replays~Repeticiones~Replays~Powtórki
По уровню~By tier~За рівнем~Nach Stufe~Par rang~Por nivel~Por nível~Wg poziomu
По типу~By type~За типом~Nach Typ~Par type~Por tipo~Por tipo~Wg typu
Танк~Tank~Танк~Panzer~Char~Tanque~Tanque~Czołg
Уровень~Tier~Рівень~Stufe~Rang~Nivel~Nível~Poziom
Тип~Type~Тип~Typ~Type~Tipo~Tipo~Typ
Убийства~Kills~Вбивства~Abschüsse~Destructions~Bajas~Abates~Zabicia
Смерти~Deaths~Смерті~Tode~Morts~Muertes~Mortes~Śmierci
Последние 10~Last 10~Останні 10~Letzte 10~10 derniers~Últimas 10~Últimas 10~Ostatnie 10
Избранные~Favourites~Обрані~Favoriten~Favoris~Favoritos~Favoritos~Ulubione
Пока нет боёв. Сыграйте, и бой появится здесь~No battles yet. Play one and it appears here~Боїв ще немає. Зіграйте, і бій з'явиться тут~Noch keine Gefechte. Spiele eins, dann erscheint es hier~Aucune bataille. Jouez-en une et elle apparaîtra ici~Aún no hay batallas. Juega una y aparecerá aquí~Ainda não há batalhas. Jogue uma e ela aparece aqui~Brak bitew. Zagraj, a pojawi się tutaj
Нажмите на звезду возле боя, чтобы сохранить его~Tap the star next to a battle to keep it~Натисніть на зірку біля бою, щоб зберегти його~Tippe auf den Stern, um ein Gefecht zu behalten~Touchez l'étoile pour garder une bataille~Toca la estrella para guardar una batalla~Toque na estrela para guardar uma batalha~Dotknij gwiazdki, aby zachować bitwę
урон %d, убийств %d~damage %d, kills %d~шкода %d, вбивств %d~Schaden %d, Abschüsse %d~dégâts %d, détruits %d~daño %d, bajas %d~dano %d, abates %d~obrażenia %d, zabicia %d
Смотреть~Watch~Дивитися~Ansehen~Regarder~Ver~Assistir~Oglądaj
Не получилось открыть реплей~Could not open the replay~Не вдалося відкрити реплей~Replay ließ sich nicht öffnen~Impossible d'ouvrir le replay~No se pudo abrir la repetición~Não foi possível abrir o replay~Nie udało się otworzyć powtórki
Другой танк~Next tank~Інший танк~Nächster Panzer~Autre char~Otro tanque~Outro tanque~Inny czołg
-10 с~-10 s~-10 с~-10 s~-10 s~-10 s~-10 s~-10 s
+10 с~+10 s~+10 с~+10 s~+10 s~+10 s~+10 s~+10 s
Пуск~Play~Пуск~Start~Lecture~Reproducir~Tocar~Start
Пауза~Pause~Пауза~Pause~Pause~Pausa~Pausa~Pauza
КОМБО~ALL~КОМБО~KOMBI~COMBO~COMBO~COMBO~KOMBO
РЕМ+~REP+~РЕМ+~REP+~REP+~REP+~REP+~NAP+
АПТ+~MED+~АПТ+~MED+~SOIN+~BOT+~KIT+~APT+
АВТО~AUTO~АВТО~AUTO~AUTO~AUTO~AUTO~AUTO
ТУРБО~TURBO~ТУРБО~TURBO~TURBO~TURBO~TURBO~TURBO
ПОЧ~FIX~ЛАГ~FLICK~RÉPAR~ARREG~REPAR~NAPR
СИГН~FLARE~СИГН~SIGNAL~FUSÉE~BENGA~SINAL~FLARA
УДАР~STRIKE~УДАР~SCHLAG~FRAPPE~ATAQUE~ATAQUE~NALOT
Большой ремкомплект~Large repair kit~Великий ремкомплект~Großes Reparaturset~Grand kit de réparation~Gran kit de reparación~Grande kit de reparo~Duży zestaw naprawczy
Набор механика~Mechanic's set~Набір механіка~Mechanikerset~Kit de mécanicien~Kit del mecánico~Kit do mecânico~Zestaw mechanika
Большая аптечка~Large first aid kit~Велика аптечка~Großer Verbandkasten~Grande trousse de soins~Botiquín grande~Kit médico grande~Duża apteczka
Ремкомплект~Repair kit~Ремкомплект~Reparaturset~Kit de réparation~Kit de reparación~Kit de reparo~Zestaw naprawczy
Аптечка~First aid kit~Аптечка~Verbandkasten~Trousse de soins~Botiquín~Kit médico~Apteczka
Огнетушитель~Extinguisher~Вогнегасник~Feuerlöscher~Extincteur~Extintor~Extintor~Gaśnica
Автоогнетушитель~Auto extinguisher~Автовогнегасник~Löschautomatik~Extincteur automatique~Extintor automático~Extintor automático~Gaśnica automatyczna
Турбонаддув~Turbocharger~Турбонаддув~Turbolader~Turbo~Turbo~Turbo~Turbosprężarka
Полевая починка~Field repairs~Польовий ремонт~Feldreparatur~Réparation de campagne~Reparación de campo~Reparo de campo~Naprawa polowa
Дымовая шашка~Smoke grenade~Димова шашка~Rauchgranate~Fumigène~Granada de humo~Granada de fumaça~Świeca dymna
Навесная броня~Add-on armor~Навісна броня~Zusatzpanzerung~Blindage additionnel~Blindaje adicional~Blindagem extra~Dodatkowy pancerz
Сигнальная ракета~Signal flare~Сигнальна ракета~Leuchtrakete~Fusée éclairante~Bengala~Sinalizador~Flara
Мина~Mine~Міна~Mine~Mine~Mina~Mina~Mina
Артудар~Artillery strike~Артудар~Artillerieschlag~Frappe d'artillerie~Ataque de artillería~Ataque de artilharia~Nalot artyleryjski
Хорошее топливо~Good fuel~Гарне пальне~Guter Treibstoff~Bon carburant~Buen combustible~Bom combustível~Dobre paliwo
Бинокль~Binoculars~Бінокль~Fernglas~Jumelles~Prismáticos~Binóculo~Lornetka
Отборный порох~Select powder~Добірний порох~Edelpulver~Poudre de choix~Pólvora selecta~Pólvora selecionada~Wyborowy proch
ремонт, аптечка и огнетушитель сразу~repair, first aid and extinguisher at once~ремонт, аптечка і вогнегасник разом~Reparatur, Erste Hilfe und Löschen zugleich~réparation, soins et extincteur à la fois~reparación, botiquín y extintor a la vez~reparo, primeiros socorros e extintor juntos~naprawa, apteczka i gaśnica naraz
чинит один модуль~repairs one module~лагодить один модуль~repariert ein Modul~répare un module~repara un módulo~conserta um módulo~naprawia jeden moduł
чинит все модули~repairs all modules~лагодить усі модулі~repariert alle Module~répare tous les modules~repara todos los módulos~conserta todos os módulos~naprawia wszystkie moduły
лечит одного танкиста~heals one crew member~лікує одного танкіста~heilt ein Besatzungsmitglied~soigne un membre d'équipage~cura a un tripulante~cura um tripulante~leczy jednego czołgistę
лечит весь экипаж~heals the whole crew~лікує весь екіпаж~heilt die ganze Besatzung~soigne tout l'équipage~cura a toda la tripulación~cura toda a tripulação~leczy całą załogę
тушит пожар~puts out fire~гасить пожежу~löscht den Brand~éteint l'incendie~apaga el fuego~apaga o fogo~gasi pożar
сам тушит пожар~puts out fire by itself~сам гасить пожежу~löscht den Brand selbst~éteint l'incendie tout seul~apaga el fuego solo~apaga o fogo sozinho~sam gasi pożar
+35% скорости на 8 секунд~+35% speed for 8 seconds~+35% швидкості на 8 секунд~+35% Tempo für 8 Sekunden~+35 % de vitesse pendant 8 s~+35% de velocidad por 8 s~+35% de velocidade por 8 s~+35% prędkości na 8 sekund
+60% скорости на 6 секунд~+60% speed for 6 seconds~+60% швидкості на 6 секунд~+60% Tempo für 6 Sekunden~+60 % de vitesse pendant 6 s~+60% de velocidad por 6 s~+60% de velocidade por 6 s~+60% prędkości na 6 sekund
перезарядка быстрее на 30% на 8 секунд~reload 30% faster for 8 seconds~перезарядка швидша на 30% на 8 секунд~30% schneller laden für 8 Sekunden~recharge 30 % plus rapide pendant 8 s~recarga 30% más rápida por 8 s~recarga 30% mais rápida por 8 s~przeładowanie 30% szybsze na 8 sekund
возвращает 25% прочности~restores 25% of hit points~повертає 25% міцності~stellt 25% Struktur her~rend 25 % des points de vie~recupera 25% de resistencia~restaura 25% da resistência~przywraca 25% wytrzymałości
дым скрывает вас на 5 секунд~smoke hides you for 5 seconds~дим ховає вас на 5 секунд~Rauch verbirgt Sie 5 Sekunden~la fumée vous cache 5 s~el humo te oculta 5 s~a fumaça esconde você por 5 s~dym ukrywa cię na 5 sekund
гасит 65% урона 4 секунды~blocks 65% damage for 4 seconds~гасить 65% шкоди 4 секунди~fängt 4 Sekunden 65% Schaden ab~bloque 65 % des dégâts 4 s~bloquea 65% del daño 4 s~bloqueia 65% do dano por 4 s~blokuje 65% obrażeń przez 4 sekundy
показывает всех врагов на 5 секунд~reveals all enemies for 5 seconds~показує всіх ворогів на 5 секунд~zeigt alle Gegner 5 Sekunden~révèle tous les ennemis 5 s~muestra a todos los enemigos 5 s~revela todos os inimigos por 5 s~pokazuje wszystkich wrogów na 5 sekund
оставляет мину позади танка~drops a mine behind the tank~залишає міну позаду танка~legt eine Mine hinter den Panzer~pose une mine derrière le char~deja una mina detrás del tanque~deixa uma mina atrás do tanque~zostawia minę za czołgiem
удар по ближайшему врагу~strike on the nearest enemy~удар по найближчому ворогу~Schlag auf den nächsten Gegner~frappe sur l'ennemi le plus proche~ataque al enemigo más cercano~ataque ao inimigo mais próximo~nalot na najbliższego wroga
скорость, обзор и заряжание +6%~speed, view and loading +6%~швидкість, огляд і заряджання +6%~Tempo, Sicht und Laden +6%~vitesse, vision et recharge +6 %~velocidad, visión y recarga +6%~velocidade, visão e recarga +6%~prędkość, widoczność i ładowanie +6%
скорость +8%~speed +8%~швидкість +8%~Tempo +8%~vitesse +8 %~velocidad +8%~velocidade +8%~prędkość +8%
обзор +10%~view range +10%~огляд +10%~Sichtweite +10%~vision +10 %~visión +10%~visão +10%~widoczność +10%
урон +5%~damage +5%~шкода +5%~Schaden +5%~dégâts +5 %~daño +5%~dano +5%~obrażenia +5%
Снаряжение: выбрано %d из %d~Consumables: %d of %d chosen~Спорядження: вибрано %d з %d~Verbrauch: %d von %d gewählt~Consommables : %d sur %d choisis~Consumibles: %d de %d elegidos~Consumíveis: %d de %d escolhidos~Ekwipunek: wybrano %d z %d
Цена в серебре за применение; «весь бой» платится в начале боя~Price in silver per use; "whole battle" is paid at battle start~Ціна в сріблі за застосування; «весь бій» сплачується на початку бою~Preis in Silber pro Einsatz; „ganzes Gefecht" wird am Start bezahlt~Prix en argent par usage ; « tout le combat » est payé au début~Precio en plata por uso; "toda la batalla" se paga al empezar~Preço em prata por uso; "batalha toda" é pago no início~Cena w srebrze za użycie; „cała bitwa" płatne na starcie
весь бой~whole battle~весь бій~ganzes Gefecht~tout le combat~toda la batalla~batalha toda~cała bitwa
Ещё >~More >~Ще >~Mehr >~Plus >~Más >~Mais >~Więcej >
Сейчас не нужно~Not needed now~Зараз не потрібно~Gerade nicht nötig~Inutile pour l'instant~Ahora no hace falta~Não precisa agora~Teraz niepotrzebne
Не хватает серебра~Not enough silver~Не вистачає срібла~Nicht genug Silber~Pas assez d'argent~No hay suficiente plata~Prata insuficiente~Za mało srebra
Снаряжение: -%d серебра~Consumables: -%d silver~Спорядження: -%d срібла~Verbrauch: -%d Silber~Consommables : -%d argent~Consumibles: -%d plata~Consumíveis: -%d prata~Ekwipunek: -%d srebra
ТРАК~TRACK~ТРАК~KETTE~CHEN.~ORUGA~LAGAR~GĄSIE
ХОД~DRIVE~ХІД~ANTR.~ROUL.~TREN~TREM~NAPĘD
ОРУД~GUN~ГАРМ~ROHR~CANON~CAÑÓN~CANHÃO~DZIAŁO
СВАР~WELD~ЗВАР~SCHW.~SOUD.~SOLD.~SOLDA~SPAW
НАШ~SALTS~НАШ~SALZ~SELS~SALES~SAIS~SOLE
ПЕНА~FOAM~ПІНА~SCHAUM~MOUSSE~ESPUMA~ESPUMA~PIANA
Запасные траки~Spare tracks~Запасні траки~Ersatzkettenglieder~Patins de rechange~Orugas de repuesto~Lagartas reserva~Zapasowe ogniwa
Набор водителя~Driver's kit~Набір водія~Fahrerset~Kit du pilote~Kit del conductor~Kit do piloto~Zestaw kierowcy
Оружейный набор~Gunsmith kit~Збройовий набір~Waffenmeisterset~Kit d'armurier~Kit de armero~Kit de armeiro~Zestaw rusznikarza
Сварочный набор~Welding kit~Зварювальний набір~Schweißset~Kit de soudure~Kit de soldadura~Kit de solda~Zestaw spawalniczy
Нашатырь~Smelling salts~Нашатир~Riechsalz~Sels d'ammoniaque~Sales de amoníaco~Sais de amônia~Sole trzeźwiące
Пенный огнетушитель~Foam extinguisher~Пінний вогнегасник~Schaumlöscher~Extincteur à mousse~Extintor de espuma~Extintor de espuma~Gaśnica pianowa
чинит только гусеницу~repairs only the track~лагодить лише гусеницю~repariert nur die Kette~répare seulement la chenille~repara solo la oruga~conserta só a lagarta~naprawia tylko gąsienicę
чинит двигатель и гусеницу~repairs engine and track~лагодить двигун і гусеницю~repariert Motor und Kette~répare moteur et chenille~repara motor y oruga~conserta motor e lagarta~naprawia silnik i gąsienicę
чинит орудие, башню и боеукладку~repairs gun, turret and ammo rack~лагодить гармату, башту й боєукладку~repariert Kanone, Turm und Munitionslager~répare canon, tourelle et râtelier~repara cañón, torreta y munición~conserta canhão, torre e munição~naprawia działo, wieżę i amunicję
лечит командира и наводчика~heals commander and gunner~лікує командира й навідника~heilt Kommandant und Richtschütze~soigne le chef et le tireur~cura al comandante y al artillero~cura o comandante e o artilheiro~leczy dowódcę i celowniczego
тушит и 15 секунд не даёт загореться~puts out fire and prevents it for 15 seconds~гасить і 15 секунд не дає загорітися~löscht und schützt 15 Sekunden~éteint et protège 15 secondes~apaga y protege 15 segundos~apaga e protege por 15 segundos~gasi i chroni przez 15 sekund
Сундуки~Chests~Скрині~Kisten~Coffres~Cofres~Baús~Skrzynie
Серебро~Silver~Срібло~Silber~Argent~Plata~Prata~Srebro
Опыт~XP~Досвід~EP~XP~XP~XP~XP
Усилители~Boosters~Підсилювачі~Booster~Boosters~Potenciadores~Reforços~Dopalacze
Припасы~Supplies~Припаси~Vorräte~Réserves~Suministros~Suprimentos~Zapasy
Окраски~Camos~Забарвлення~Tarnungen~Camouflages~Camuflajes~Camuflagens~Kamuflaże
Аватарки~Avatars~Аватарки~Avatare~Avatars~Avatares~Avatares~Awatary
Фоны~Backgrounds~Фони~Hintergründe~Fonds~Fondos~Fundos~Tła
Серебряный сундук~Silver chest~Срібна скриня~Silberkiste~Coffre d'argent~Cofre de plata~Baú de prata~Srebrna skrzynia
Сундук опыта~XP chest~Скриня досвіду~EP-Kiste~Coffre d'XP~Cofre de XP~Baú de XP~Skrzynia XP
Гардеробный сундук~Wardrobe chest~Гардеробна скриня~Garderobenkiste~Coffre garde-robe~Cofre de vestuario~Baú de visual~Skrzynia stylu
Сундук припасов~Supply chest~Скриня припасів~Vorratskiste~Coffre de réserves~Cofre de suministros~Baú de suprimentos~Skrzynia zapasów
Танковый сундук~Tank chest~Танкова скриня~Panzerkiste~Coffre de chars~Cofre de tanques~Baú de tanques~Skrzynia czołgów
от 15000 до 60000 серебра~15000 to 60000 silver~від 15000 до 60000 срібла~15000 bis 60000 Silber~de 15000 à 60000 argent~de 15000 a 60000 de plata~de 15000 a 60000 de prata~od 15000 do 60000 srebra
от 1500 до 6000 свободного опыта~1500 to 6000 free XP~від 1500 до 6000 вільного досвіду~1500 bis 6000 freie EP~de 1500 à 6000 XP libre~de 1500 a 6000 de XP libre~de 1500 a 6000 de XP livre~od 1500 do 6000 wolnego XP
новая аватарка, фон или окраска~new avatar, background or camo~нова аватарка, фон або забарвлення~neuer Avatar, Hintergrund oder Tarnung~nouvel avatar, fond ou camouflage~nuevo avatar, fondo o camuflaje~novo avatar, fundo ou camuflagem~nowy awatar, tło lub kamuflaż
15 случайных предметов снаряжения~15 random consumables~15 випадкових предметів спорядження~15 zufällige Verbrauchsgüter~15 consommables au hasard~15 consumibles al azar~15 consumíveis aleatórios~15 losowych przedmiotów
танк с шансом 35%%, иначе 150000 серебра~35%% tank, else 150000 silver~танк з шансом 35%%, інакше 150000 срібла~35%% Panzer, sonst 150000 Silber~35%% un char, sinon 150000 argent~35%% un tanque, si no 150000 plata~35%% um tanque, senão 150000 prata~35%% na czołg, inaczej 150000 srebra
%d серебра за 1 золото~%d silver per 1 gold~%d срібла за 1 золото~%d Silber je 1 Gold~%d argent pour 1 or~%d de plata por 1 oro~%d de prata por 1 ouro~%d srebra za 1 złoto
на любой танк~for any tank~на будь-який танк~für jeden Panzer~pour tout char~para cualquier tanque~para qualquer tanque~na dowolny czołg
+%d опыта танку~+%d tank XP~+%d досвіду танку~+%d Panzer-EP~+%d XP de char~+%d XP de tanque~+%d XP de tanque~+%d XP czołgu
только на: %s~only for: %s~лише на: %s~nur für: %s~seulement : %s~solo para: %s~só para: %s~tylko na: %s
Двойное серебро~Double silver~Подвійне срібло~Doppeltes Silber~Argent doublé~Plata doble~Prata em dobro~Podwójne srebro
Двойной свободный опыт~Double free XP~Подвійний вільний досвід~Doppelte freie EP~XP libre doublé~XP libre doble~XP livre em dobro~Podwójne wolne XP
Тройной опыт~Triple XP~Потрійний досвід~Dreifache EP~XP triplé~XP triple~XP triplo~Potrójne XP
боёв в запасе: %d~battles stored: %d~боїв у запасі: %d~Gefechte übrig: %d~combats en réserve : %d~batallas guardadas: %d~batalhas guardadas: %d~bitwy w zapasie: %d
в запасе: %d~in stock: %d~у запасі: %d~Vorrat: %d~en stock : %d~en reserva: %d~em estoque: %d~w zapasie: %d
для всех танков~for all tanks~для всіх танків~für alle Panzer~pour tous les chars~para todos los tanques~para todos os tanques~dla wszystkich czołgów
аватарка профиля~profile avatar~аватарка профілю~Profil-Avatar~avatar de profil~avatar de perfil~avatar do perfil~awatar profilu
фон профиля~profile background~фон профілю~Profilhintergrund~fond de profil~fondo de perfil~fundo do perfil~tło profilu
Куплено: %s~Bought: %s~Куплено: %s~Gekauft: %s~Acheté : %s~Comprado: %s~Comprado: %s~Kupiono: %s
танки и товары~tanks and goods~танки й товари~Panzer und Waren~chars et articles~tanques y artículos~tanques e itens~czołgi i towary
%s ×%d~%s ×%d~%s ×%d~%s ×%d~%s ×%d~%s ×%d~%s ×%d~%s ×%d
Жетоны: %d~Tokens: %d~Жетони: %d~Marken: %d~Jetons : %d~Fichas: %d~Fichas: %d~Żetony: %d
%d жет.~%d tok.~%d жет.~%d Mk.~%d jet.~%d fich.~%d fich.~%d żet.
Скорость снаряда, м/с~Shell speed, m/s~Швидкість снаряда, м/с~Geschossgeschw., m/s~Vitesse obus, m/s~Vel. proyectil, m/s~Vel. projétil, m/s~Prędkość pocisku, m/s
Продать~Sell~Продати~Verkaufen~Vendre~Vender~Vender~Sprzedaj
Точно?~Sure?~Точно?~Sicher?~Sûr ?~¿Seguro?~Certeza?~Na pewno?
Защита борта, %~Side armor, %~Захист борту, %~Seitenschutz, %~Blindage latéral, %~Blindaje lateral, %~Blindagem lateral, %~Pancerz bok, %
Скорость, км/ч~Speed, km/h~Швидкість, км/год~Tempo, km/h~Vitesse, km/h~Velocidad, km/h~Velocidade, km/h~Prędkość, km/h
Поворот корпуса, °/с~Hull traverse, °/s~Поворот корпусу, °/с~Wannendrehung, °/s~Rotation caisse, °/s~Giro del casco, °/s~Giro do casco, °/s~Obrót kadłuba, °/s
Наведение орудия, °/с~Gun traverse, °/s~Наведення гармати, °/с~Richten, °/s~Pointage, °/s~Puntería, °/s~Pontaria, °/s~Celowanie, °/s
Поворот башни, °/с~Turret traverse, °/s~Поворот башти, °/с~Turmdrehung, °/s~Rotation tourelle, °/s~Giro de torreta, °/s~Giro da torre, °/s~Obrót wieży, °/s
Обзор, м~View range, m~Огляд, м~Sichtweite, m~Vision, m~Visión, m~Visão, m~Widoczność, m
Маскировка стоя, %~Camo still, %~Маскування стоячи, %~Tarnung stehend, %~Camouflage à l'arrêt, %~Camuflaje parado, %~Camuflagem parado, %~Kamuflaż w miejscu, %
Маскировка в ходу, %~Camo moving, %~Маскування в русі, %~Tarnung fahrend, %~Camouflage en marche, %~Camuflaje en marcha, %~Camuflagem andando, %~Kamuflaż w ruchu, %
стоит, даёт прирост:~installed, it adds:~стоїть, дає приріст:~eingebaut, bringt:~installé, apporte :~montado, aporta:~instalado, adiciona:~zamontowany, daje:
по сравнению с %s~compared with %s~порівняно з %s~verglichen mit %s~comparé à %s~comparado con %s~comparado com %s~w porównaniu z %s
башня не вращается~no rotating turret~башта не обертається~kein Drehturm~tourelle fixe~sin torreta giratoria~torre fixa~wieża się nie obraca
стоит~installed~стоїть~eingebaut~installé~montado~instalado~zamontowany
СНЯТЬ~REMOVE~ЗНЯТИ~AUSBAUEN~RETIRER~QUITAR~REMOVER~ZDEJMIJ
УСТАНОВИТЬ~INSTALL~ВСТАНОВИТИ~EINBAUEN~INSTALLER~MONTAR~INSTALAR~ZAMONTUJ
у этого танка стоит всегда~always installed on this tank~на цьому танку стоїть завжди~bei diesem Panzer immer eingebaut~toujours installé sur ce char~siempre montado en este carro~sempre instalado neste tanque~w tym czołgu zawsze zamontowany
КУПИТЬ: %d серебра~BUY: %d silver~КУПИТИ: %d срібла~KAUFEN: %d Silber~ACHETER : %d argent~COMPRAR: %d plata~COMPRAR: %d prata~KUP: %d srebra
КУПИТЬ: %d золота~BUY: %d gold~КУПИТИ: %d золота~KAUFEN: %d Gold~ACHETER : %d or~COMPRAR: %d oro~COMPRAR: %d ouro~KUP: %d złota
сначала купите танк~buy the tank first~спочатку купіть танк~zuerst den Panzer kaufen~achetez d'abord le char~primero compra el carro~compre o tanque antes~najpierw kup czołg
сначала купите %s~first buy %s~спочатку купіть %s~zuerst %s kaufen~achetez d'abord %s~primero compra %s~compre antes %s~najpierw kup %s
сначала~first~спочатку~zuerst~d'abord~primero~antes~najpierw
сначала: %s на %s~first: %s on %s~спочатку: %s на %s~zuerst: %s bei %s~d'abord : %s sur %s~primero: %s en %s~antes: %s no %s~najpierw: %s w %s
ИЗУЧИТЬ: %d опыта~RESEARCH: %d XP~ВИВЧИТИ: %d досвіду~FORSCHEN: %d EP~RECHERCHER : %d XP~INVESTIGAR: %d XP~PESQUISAR: %d XP~ZBADAJ: %d PD
Открыть >~Open >~Відкрити >~Öffnen >~Ouvrir >~Abrir >~Abrir >~Otwórz >
Выбран~Selected~Обрано~Gewählt~Choisi~Elegido~Escolhido~Wybrany
Выбрать для боя~Select for battle~Обрати для бою~Für Gefecht wählen~Choisir pour le combat~Elegir para la batalla~Escolher para batalha~Wybierz do bitwy
МАГАЗИН~SHOP~КРАМНИЦЯ~LADEN~BOUTIQUE~TIENDA~LOJA~SKLEP
Премиум~Premium~Преміум~Premium~Premium~Premium~Premium~Premium
Коллекционные~Collector~Колекційні~Sammler~Collection~De colección~De coleção~Kolekcjonerskie
Покупаются за золото, выпадают из сундуков. Свободка и серебро x%s~Bought with gold or found in chests. Free XP and silver x%s~Купуються за золото, випадають зі скринь. Вільний досвід і срібло x%s~Für Gold oder aus Kisten. Freie EP und Silber x%s~Contre de l'or ou dans les coffres. XP libre et argent x%s~Con oro o en cofres. XP libre y plata x%s~Com ouro ou em baús. XP livre e prata x%s~Za złoto lub ze skrzyń. Wolne PD i srebro x%s
ВАША НАГРАДА~YOUR REWARD~ВАША НАГОРОДА~DEINE BELOHNUNG~VOTRE RÉCOMPENSE~TU PREMIO~SEU PRÊMIO~TWOJA NAGRODA
НАГРАДА~REWARD~НАГОРОДА~BELOHNUNG~HEBDO~SEMANAL~SEMANAL~TYGODNIOWA
и ещё %d~and %d more~і ще %d~und %d weitere~et %d de plus~y %d más~e mais %d~i jeszcze %d
Забрать~Claim~Забрати~Nehmen~Prendre~Recoger~Resgatar~Odbierz
получен~claimed~отримано~erhalten~reçu~recibido~recebido~odebrane
получено~claimed~отримано~erhalten~reçu~recibido~recebido~odebrane
ОТКРЫТЬ~OPEN~ВІДКРИТИ~ÖFFNEN~OUVRIR~ABRIR~ABRIR~OTWÓRZ
готово~done~готово~fertig~fait~hecho~feito~gotowe
ЗАДАНИЯ~MISSIONS~ЗАВДАННЯ~AUFTRÄGE~MISSIONS~MISIONES~MISSÕES~ZADANIA
Сегодня: %d очков~Today: %d points~Сьогодні: %d очок~Heute: %d Punkte~Aujourd'hui : %d points~Hoy: %d puntos~Hoje: %d pontos~Dziś: %d pkt
%d очков~%d points~%d очок~%d Punkte~%d points~%d puntos~%d pontos~%d pkt
+%d очков~+%d points~+%d очок~+%d Punkte~+%d points~+%d puntos~+%d pontos~+%d pkt
НЕДЕЛЬНАЯ~WEEKLY~ТИЖНЕВА~WOCHEN-~RÉCOMPENSE~PREMIO~PRÊMIO~NAGRODA
Очки за неделю: %d~Weekly points: %d~Очки за тиждень: %d~Wochenpunkte: %d~Points de la semaine : %d~Puntos semanales: %d~Pontos da semana: %d~Punkty tygodnia: %d
Дневные обновятся через~Daily reset in~Денні оновляться через~Tagesaufträge neu in~Quotidiennes dans~Diarias en~Diárias em~Dzienne za
%d ч %02d мин~%d h %02d min~%d год %02d хв~%d Std %02d Min~%d h %02d min~%d h %02d min~%d h %02d min~%d godz. %02d min
Недельные: в понедельник~Weekly: on Monday~Тижневі: у понеділок~Wöchentlich: am Montag~Hebdo : lundi~Semanales: el lunes~Semanais: na segunda~Tygodniowe: w poniedziałek
в 00:00 (ещё дней: %d)~at 00:00 (days left: %d)~о 00:00 (ще днів: %d)~um 00:00 (noch %d Tage)~à 00:00 (jours : %d)~a las 00:00 (días: %d)~às 00:00 (dias: %d)~o 00:00 (dni: %d)
Старые сундуки: %d, открыть~Old chests: %d, open~Старі скрині: %d, відкрити~Alte Kisten: %d, öffnen~Anciens coffres : %d, ouvrir~Cofres antiguos: %d, abrir~Baús antigos: %d, abrir~Stare skrzynie: %d, otwórz
БАТЛ ПАСС~BATTLE PASS~БОЙОВИЙ ПРОПУСК~GEFECHTSPASS~PASSE DE COMBAT~PASE DE BATALLA~PASSE DE BATALHA~KARNET BOJOWY
Уровень %d из %d.  До нового сезона дней: %d~Level %d of %d.  Days until new season: %d~Рівень %d з %d.  Днів до нового сезону: %d~Stufe %d von %d.  Neue Saison in %d Tagen~Niveau %d sur %d.  Nouvelle saison : %d j~Nivel %d de %d.  Nueva temporada en %d días~Nível %d de %d.  Nova temporada em %d dias~Poziom %d z %d.  Nowy sezon za %d dni
Задания пасса на сегодня (каждое даёт уровень):~Today's pass missions (each gives a level):~Завдання пропуску на сьогодні (кожне дає рівень):~Heutige Passaufträge (jeder gibt eine Stufe):~Missions du jour (un niveau chacune) :~Misiones de hoy (cada una da un nivel):~Missões de hoje (cada uma dá um nível):~Dzisiejsze zadania (każde daje poziom):
+1 ур.~+1 lvl~+1 рів.~+1 St.~+1 niv.~+1 niv.~+1 nív.~+1 poz.
закрыто~locked~закрито~gesperrt~verrouillé~bloqueado~bloqueado~zamknięte
Дальше >~Next >~Далі >~Weiter >~Suivant >~Siguiente >~Próximo >~Dalej >
Страница %d из %d~Page %d of %d~Сторінка %d з %d~Seite %d von %d~Page %d sur %d~Página %d de %d~Página %d de %d~Strona %d z %d
Забрать всё: %d~Claim all: %d~Забрати все: %d~Alle nehmen: %d~Tout prendre : %d~Recoger todo: %d~Resgatar tudo: %d~Odbierz wszystko: %d
%s (с уровня %s)~%s (from tier %s)~%s (з рівня %s)~%s (ab Stufe %s)~%s (dès le rang %s)~%s (desde nivel %s)~%s (a partir do nível %s)~%s (od poziomu %s)
поставить~fit~поставити~einbauen~monter~montar~instalar~załóż
все лёгкие танки~all light tanks~усі легкі танки~alle leichten Panzer~tous les chars légers~todos los carros ligeros~todos os tanques leves~wszystkie czołgi lekkie
все средние танки~all medium tanks~усі середні танки~alle mittleren Panzer~tous les chars moyens~todos los carros medios~todos os tanques médios~wszystkie czołgi średnie
все тяжёлые танки~all heavy tanks~усі важкі танки~alle schweren Panzer~tous les chars lourds~todos los carros pesados~todos os tanques pesados~wszystkie czołgi ciężkie
все ПТ-САУ~all tank destroyers~усі ПТ-САУ~alle Jagdpanzer~tous les chasseurs~todos los cazacarros~todos os caça-tanques~wszystkie niszczyciele
вся артиллерия~all artillery~уся артилерія~gesamte Artillerie~toute l'artillerie~toda la artillería~toda a artilharia~cała artyleria
Аа~Aa~Аа~Aa~Aa~Aa~Aa~Aa
Стереть~Erase~Стерти~Löschen~Effacer~Borrar~Apagar~Kasuj
Отмена~Cancel~Скасувати~Abbrechen~Annuler~Cancelar~Cancelar~Anuluj
Далее~Next~Далі~Weiter~Suivant~Siguiente~Próximo~Dalej
Готово~Done~Готово~Fertig~Valider~Listo~Pronto~Gotowe
Вход~Sign in~Вхід~Anmelden~Connexion~Entrar~Entrar~Logowanie
Выберите аккаунт~Choose an account~Оберіть акаунт~Konto wählen~Choisissez un compte~Elige una cuenta~Escolha uma conta~Wybierz konto
Создайте аккаунт, чтобы начать~Create an account to start~Створіть акаунт, щоб почати~Erstelle ein Konto, um zu starten~Créez un compte pour commencer~Crea una cuenta para empezar~Crie uma conta para começar~Utwórz konto, aby zacząć
Ещё~More~Ще~Mehr~Plus~Más~Mais~Więcej
Новый аккаунт~New account~Новий акаунт~Neues Konto~Nouveau compte~Cuenta nueva~Nova conta~Nowe konto
Новый~New~Новий~Neu~Nouveau~Nueva~Nova~Nowe
Регистрация~Registration~Реєстрація~Registrierung~Inscription~Registro~Registro~Rejestracja
Ещё раз~Repeat~Ще раз~Wiederholen~Répéter~Repetir~Repetir~Powtórz
Загрузить из файла~Load from file~Завантажити з файлу~Aus Datei laden~Charger un fichier~Cargar de archivo~Carregar de arquivo~Wczytaj z pliku
Аккаунт %s добавлен, войдите с паролем~Account %s added, sign in with password~Акаунт %s додано, увійдіть з паролем~Konto %s hinzugefügt, bitte anmelden~Compte %s ajouté, connectez-vous~Cuenta %s añadida, inicia sesión~Conta %s adicionada, entre com a senha~Dodano konto %s, zaloguj się
Файл повреждён~File is damaged~Файл пошкоджено~Datei beschädigt~Fichier endommagé~Archivo dañado~Arquivo danificado~Plik uszkodzony
ПРОФИЛЬ~PROFILE~ПРОФІЛЬ~PROFIL~PROFIL~PERFIL~PERFIL~PROFIL
Аккаунт~Account~Акаунт~Konto~Compte~Cuenta~Conta~Konto
пароль, перенос~password, transfer~пароль, перенесення~Passwort, Umzug~mot de passe, transfert~clave, traspaso~senha, transferência~hasło, przenoszenie
Уровень %d.  В игре с %s~Level %d.  Playing since %s~Рівень %d.  У грі з %s~Stufe %d.  Dabei seit %s~Niveau %d.  Joueur depuis %s~Nivel %d.  Juega desde %s~Nível %d.  Joga desde %s~Poziom %d.  W grze od %s
Сменить аватарку~Change avatar~Змінити аватарку~Avatar ändern~Changer d'avatar~Cambiar avatar~Trocar avatar~Zmień awatar
Сменить фон~Change background~Змінити тло~Hintergrund~Changer le fond~Cambiar fondo~Trocar fundo~Zmień tło
Бои~Battles~Бої~Gefechte~Combats~Batallas~Batalhas~Bitwy
Средний урон~Average damage~Середня шкода~Schaden im Schnitt~Dégâts moyens~Daño medio~Dano médio~Średnie obrażenia
Лучший урон~Best damage~Найкраща шкода~Höchster Schaden~Meilleurs dégâts~Mejor daño~Melhor dano~Najlepsze obrażenia
Средний опыт~Average XP~Середній досвід~EP im Schnitt~XP moyenne~XP media~XP média~Średnie PD
Точность~Accuracy~Точність~Trefferquote~Précision~Precisión~Precisão~Celność
Уничтожено за бой~Most kills~Знищено за бій~Meiste Abschüsse~Record de chars~Récord de bajas~Recorde de abates~Rekord zniszczeń
Танки с отметками~Tanks with marks~Танки з відмітками~Panzer mit Abzeichen~Chars marqués~Carros con marcas~Tanques com marcas~Czołgi ze znakami
Урон, опыт, точность и рекорды считаются только в обычных боях: Захват, Командный, Каждый за себя~Damage, XP, accuracy and records count only in Capture, Team and Free for all~Шкода, досвід, точність і рекорди — лише в боях: Захоплення, Командний, Кожен за себе~Schaden, EP und Rekorde zählen nur in Eroberung, Team und Jeder gegen jeden~Statistiques comptées en Capture, Équipe et Chacun pour soi~Las estadísticas cuentan en Captura, Equipo y Todos contra todos~Estatísticas contam em Captura, Equipe e Todos contra todos~Statystyki liczone w: Przejęcie, Drużynowa, Każdy na każdego
Танков в ангаре: %d из %d.  Всего уничтожено: %d~Tanks owned: %d of %d.  Total kills: %d~Танків в ангарі: %d з %d.  Усього знищено: %d~Panzer: %d von %d.  Abschüsse gesamt: %d~Chars : %d sur %d.  Détruits au total : %d~Carros: %d de %d.  Bajas totales: %d~Tanques: %d de %d.  Abates totais: %d~Czołgi: %d z %d.  Zniszczonych razem: %d
АВАТАРКИ~AVATARS~АВАТАРКИ~AVATARE~AVATARS~AVATARES~AVATARES~AWATARY
ФОНЫ ПРОФИЛЯ~BACKGROUNDS~ТЛА ПРОФІЛЮ~HINTERGRÜNDE~FONDS DE PROFIL~FONDOS~FUNDOS~TŁA PROFILU
выбрано~selected~обрано~gewählt~choisi~elegido~escolhido~wybrane
нажмите~tap~натисніть~antippen~touchez~toca~toque~dotknij
из сундука~from chest~зі скрині~aus Kisten~des coffres~de cofres~de baús~ze skrzyni
Новые выпадают из сундуков за задания и батл пасс~New ones drop from mission and battle pass chests~Нові випадають зі скринь за завдання та пропуск~Neue gibt es in Kisten aus Aufträgen und Pass~De nouveaux sortent des coffres de missions et du passe~Hay nuevos en cofres de misiones y del pase~Novos saem de baús de missões e do passe~Nowe wypadają ze skrzyń za zadania i karnet
АККАУНТ: %s~ACCOUNT: %s~АКАУНТ: %s~KONTO: %s~COMPTE : %s~CUENTA: %s~CONTA: %s~KONTO: %s
Сменить аккаунт~Switch account~Змінити акаунт~Konto wechseln~Changer de compte~Cambiar de cuenta~Trocar de conta~Zmień konto
выйти из этого~sign out of this one~вийти з цього~aus diesem abmelden~quitter celui-ci~salir de esta~sair desta~wyloguj z tego
Сменить пароль~Change password~Змінити пароль~Passwort ändern~Changer le mot de passe~Cambiar contraseña~Trocar senha~Zmień hasło
Пароль изменён~Password changed~Пароль змінено~Passwort geändert~Mot de passe modifié~Contraseña cambiada~Senha alterada~Hasło zmienione
Новый пароль~New password~Новий пароль~Neues Passwort~Nouveau mot de passe~Contraseña nueva~Nova senha~Nowe hasło
Сохранить в файл~Save to file~Зберегти у файл~In Datei sichern~Exporter en fichier~Guardar en archivo~Salvar em arquivo~Zapisz do pliku
Сохранено~Saved~Збережено~Gespeichert~Enregistré~Guardado~Salvo~Zapisano
Удалить аккаунт~Delete account~Видалити акаунт~Konto löschen~Supprimer le compte~Eliminar cuenta~Excluir conta~Usuń konto
вместе с прогрессом~including progress~разом із прогресом~samt Fortschritt~avec la progression~con el progreso~com o progresso~razem z postępem
Аккаунт удалён~Account deleted~Акаунт видалено~Konto gelöscht~Compte supprimé~Cuenta eliminada~Conta excluída~Konto usunięte
Удаление: введите пароль~Delete: enter password~Видалення: введіть пароль~Löschen: Passwort eingeben~Suppression : mot de passe~Eliminar: escribe la clave~Excluir: digite a senha~Usuwanie: podaj hasło
ВЫБОР БОЯ~CHOOSE BATTLE~ВИБІР БОЮ~GEFECHT WÄHLEN~CHOIX DU COMBAT~ELIGE BATALLA~ESCOLHA A BATALHA~WYBÓR BITWY
Карта выбирается случайно~The map is random~Карта обирається випадково~Karte wird zufällig gewählt~Carte aléatoire~El mapa es aleatorio~Mapa aleatório~Mapa jest losowa
%s ещё в бою. Выберите в ангаре другой танк~%s is still in battle. Pick another tank~%s ще в бою. Оберіть інший танк~%s ist noch im Gefecht. Anderen wählen~%s est encore au combat. Changez de char~%s sigue en batalla. Elige otro~%s ainda está em batalha. Escolha outro~%s wciąż walczy. Wybierz inny
СТАРТ~START~СТАРТ~START~DÉMARRER~EMPEZAR~INICIAR~START
НАГРАДЫ~AWARDS~НАГОРОДИ~ERFOLGE~MÉDAILLES~LOGROS~CONQUISTAS~ODZNACZENIA
НАСТРОЙКИ~SETTINGS~НАЛАШТУВАННЯ~OPTIONEN~RÉGLAGES~AJUSTES~AJUSTES~USTAWIENIA
Автонаводка~Auto-aim~Автонаведення~Zielhilfe~Visée auto~Autoapuntado~Mira automática~Autocelowanie
Звуки~Sounds~Звуки~Töne~Sons~Sonidos~Sons~Dźwięki
Музыка~Music~Музика~Musik~Musique~Música~Música~Muzyka
Много эффектов~Extra effects~Багато ефектів~Viele Effekte~Effets riches~Muchos efectos~Muitos efeitos~Dużo efektów
Показывать FPS~Show FPS~Показувати FPS~FPS anzeigen~Afficher les FPS~Mostrar FPS~Mostrar FPS~Pokaż FPS
Растягивание экрана: %s~Screen scaling: %s~Розтягування екрана: %s~Skalierung: %s~Mise à l'échelle : %s~Escalado: %s~Escala: %s~Skalowanie: %s
видеочипом~GPU~відеочипом~GPU~GPU~GPU~GPU~GPU
процессором~CPU~процесором~CPU~CPU~CPU~CPU~CPU
процессор~CPU~процесор~CPU~CPU~CPU~CPU~CPU
ОГОНЬ~FIRE~ВОГОНЬ~FEUER~FEU~FUEGO~FOGO~OGIEŃ
обыч.~std~звич.~Std.~std.~norm.~com.~zwyk.
брон.~AP~брон.~PzGr~AP~AP~AP~AP
ПОБЕДА~VICTORY~ПЕРЕМОГА~SIEG~VICTOIRE~VICTORIA~VITÓRIA~ZWYCIĘSTWO
ПОРАЖЕНИЕ~DEFEAT~ПОРАЗКА~NIEDERLAGE~DÉFAITE~DERROTA~DERROTA~PORAŻKA
НИЧЬЯ~DRAW~НІЧИЯ~UNENTSCHIEDEN~ÉGALITÉ~EMPATE~EMPATE~REMIS
Нанесено урона~Damage dealt~Завдано шкоди~Verursachter Schaden~Dégâts infligés~Daño causado~Dano causado~Zadane obrażenia
Урон по вашему засвету~Assisted by your spotting~Шкода по вашому засвіту~Aufklärungsschaden~Dégâts sur repérage~Daño por tu detección~Dano por sua detecção~Obrażenia z wykrycia
Засвечено танков~Tanks spotted~Виявлено танків~Aufgeklärte Panzer~Chars repérés~Carros detectados~Tanques detectados~Wykryte czołgi
Выстрелов~Shots~Пострілів~Schüsse~Tirs~Disparos~Disparos~Strzały
Попаданий~Hits~Влучань~Treffer~Impacts~Impactos~Acertos~Trafienia
Пробитий~Penetrations~Пробиттів~Durchschläge~Pénétrations~Perforaciones~Perfurações~Przebicia
Получено урона~Damage taken~Отримано шкоди~Erlittener Schaden~Dégâts subis~Daño recibido~Dano recebido~Otrzymane obrażenia
Отбито бронёй~Damage blocked~Відбито бронею~Geblockter Schaden~Dégâts bloqués~Daño bloqueado~Dano bloqueado~Zablokowane
Опыт танка: +%d     свободный: +%d~Tank XP: +%d     free: +%d~Досвід танка: +%d     вільний: +%d~Panzer-EP: +%d     frei: +%d~XP du char : +%d     libre : +%d~XP del carro: +%d     libre: +%d~XP do tanque: +%d     livre: +%d~PD czołgu: +%d     wolne: +%d
Серебро: +%d   Золото: +%d   Жетоны: +%d~Silver: +%d   Gold: +%d   Tokens: +%d~Срібло: +%d   Золото: +%d   Жетони: +%d~Silber: +%d   Gold: +%d   Marken: +%d~Argent : +%d   Or : +%d   Jetons : +%d~Plata: +%d   Oro: +%d   Fichas: +%d~Prata: +%d   Ouro: +%d   Fichas: +%d~Srebro: +%d   Złoto: +%d   Żetony: +%d
Бронебойные снаряды: -%d серебра~AP shells: -%d silver~Бронебійні снаряди: -%d срібла~Panzergranaten: -%d Silber~Obus perforants : -%d argent~Perforantes: -%d plata~Perfurantes: -%d prata~Pociski ppanc: -%d srebra
Задания: выполнено %d, уровней пасса +%d~Missions done: %d, pass levels +%d~Завдань виконано: %d, рівнів пропуску +%d~Aufträge: %d, Passstufen +%d~Missions : %d, niveaux du passe +%d~Misiones: %d, niveles de pase +%d~Missões: %d, níveis do passe +%d~Zadania: %d, poziomy karnetu +%d
Первая победа дня: опыт x2~First win of the day: XP x2~Перша перемога дня: досвід x2~Erster Tagessieg: EP x2~Première victoire du jour : XP x2~Primera victoria del día: XP x2~Primeira vitória do dia: XP x2~Pierwsza wygrana dnia: PD x2
Бонус танка x%s~Tank bonus x%s~Бонус танка x%s~Panzerbonus x%s~Bonus du char x%s~Bono del carro x%s~Bônus do tanque x%s~Bonus czołgu x%s
Отметка на стволе: %.2f%%  (%+.2f%%)~Gun mark: %.2f%%  (%+.2f%%)~Відмітка на стволі: %.2f%%  (%+.2f%%)~Rohrabzeichen: %.2f%%  (%+.2f%%)~Marque du canon : %.2f%%  (%+.2f%%)~Marca del cañón: %.2f%%  (%+.2f%%)~Marca do canhão: %.2f%%  (%+.2f%%)~Znak na lufie: %.2f%%  (%+.2f%%)
Чтобы не упала, нужно было: %d урона~To keep it you needed: %d damage~Щоб не впала, треба було: %d шкоди~Zum Halten nötig: %d Schaden~Pour la garder : %d dégâts~Para no bajar: %d de daño~Para não cair: %d de dano~Aby nie spadł, trzeba: %d obrażeń
Получена новая отметка!~New mark earned!~Отримано нову відмітку!~Neues Abzeichen!~Nouvelle marque !~¡Nueva marca!~Nova marca!~Nowy znak!
Отметки считаются в захвате, командном бою и «каждый за себя»~Marks count in Capture, Team and Free for all~Відмітки рахуються в захопленні, командному та «кожен за себе»~Abzeichen zählen in Eroberung, Team und Jeder gegen jeden~Marques : Capture, Équipe et Chacun pour soi~Las marcas cuentan en Captura, Equipo y Todos contra todos~Marcas contam em Captura, Equipe e Todos contra todos~Znaki liczą się w trybach: Przejęcie, Drużynowa, Każdy na każdego
Ещё бой~Play again~Ще бій~Nochmal~Rejouer~Otra batalla~Jogar de novo~Jeszcze raz
В ангар~To garage~В ангар~Zur Garage~Au garage~Al hangar~Ao hangar~Do hangaru
ВЫБРАНО~SELECTED~ОБРАНО~GEWÄHLT~CHOISI~ELEGIDO~ESCOLHIDO~WYBRANE
До возвращения в бой~Back to battle in~До повернення в бій~Zurück ins Gefecht in~Retour au combat dans~Vuelves a la batalla en~De volta à batalha em~Powrót do walki za
Выберите усиления~Choose your perks~Оберіть підсилення~Wähle Boni~Choisissez vos bonus~Elige mejoras~Escolha os bônus~Wybierz bonusy
Выбранное купится, когда закончится отсчёт~Selected perks are bought when the timer ends~Обране купиться, коли скінчиться відлік~Die Auswahl wird nach dem Countdown gekauft~Achat à la fin du décompte~Se compra al acabar la cuenta~A compra é feita no fim da contagem~Zakup po zakończeniu odliczania
%s закончил бой: %s. +%d серебра, +%d опыта~%s finished the battle: %s. +%d silver, +%d XP~%s завершив бій: %s. +%d срібла, +%d досвіду~%s: Gefecht beendet: %s. +%d Silber, +%d EP~%s a fini le combat : %s. +%d argent, +%d XP~%s terminó la batalla: %s. +%d plata, +%d XP~%s terminou a batalha: %s. +%d prata, +%d XP~%s zakończył bitwę: %s. +%d srebra, +%d PD
%s вернулся из боя: +%d серебра, +%d опыта~%s returned: +%d silver, +%d XP~%s повернувся з бою: +%d срібла, +%d досвіду~%s ist zurück: +%d Silber, +%d EP~%s est revenu : +%d argent, +%d XP~%s ha vuelto: +%d plata, +%d XP~%s voltou: +%d prata, +%d XP~%s wrócił: +%d srebra, +%d PD
Жизней не осталось~No lives left~Життів не залишилось~Keine Leben mehr~Plus de vies~No quedan vidas~Sem vidas~Brak żyć
Выйти из боя~Leave battle~Вийти з бою~Gefecht verlassen~Quitter le combat~Salir de la batalla~Sair da batalha~Opuść bitwę
Уже два танка в боях~Two tanks already fighting~Вже два танки в боях~Schon zwei im Gefecht~Déjà deux chars au combat~Ya hay dos en batalla~Já há dois em batalha~Dwa czołgi już walczą
FPS %d  расчёты %d  рисование %d  экран %d мс  %s~FPS %d  logic %d  draw %d  screen %d ms  %s~FPS %d  розрахунки %d  малювання %d  екран %d мс  %s~FPS %d  Logik %d  Zeichnen %d  Bild %d ms  %s~FPS %d  calcul %d  dessin %d  écran %d ms  %s~FPS %d  lógica %d  dibujo %d  pantalla %d ms  %s~FPS %d  lógica %d  desenho %d  tela %d ms  %s~FPS %d  logika %d  rysowanie %d  ekran %d ms  %s
Язык~Language~Мова~Sprache~Langue~Idioma~Idioma~Język
ЯЗЫК~LANGUAGE~МОВА~SPRACHE~LANGUE~IDIOMA~IDIOMA~JĘZYK
Язык~Language~Мова~Sprache~Langue~Idioma~Idioma~Język
ЯЗЫК~LANGUAGE~МОВА~SPRACHE~LANGUE~IDIOMA~IDIOMA~JĘZYK
Между выстрелами, с~Between shots, s~Між пострілами, с~Zwischen Schüssen, s~Entre les tirs, s~Entre disparos, s~Entre disparos, s~Między strzałami, s
Войдите, чтобы играть~Log in to play~Увійдіть, щоб грати~Zum Spielen anmelden~Connectez-vous pour jouer~Inicia sesión para jugar~Entre para jogar~Zaloguj się, aby grać
Войти~Log in~Увійти~Anmelden~Connexion~Entrar~Entrar~Zaloguj
по имени и паролю~with name and password~за іменем і паролем~mit Name und Passwort~avec nom et mot de passe~con nombre y contraseña~com nome e senha~nazwą i hasłem
Аккаунт не найден~Account not found~Акаунт не знайдено~Konto nicht gefunden~Compte introuvable~Cuenta no encontrada~Conta não encontrada~Nie znaleziono konta
Нет связи с интернетом~No internet connection~Немає зв'язку з інтернетом~Keine Internetverbindung~Pas de connexion internet~Sin conexión a internet~Sem conexão com a internet~Brak połączenia z internetem
Для регистрации нужен интернет~Registration needs internet~Для реєстрації потрібен інтернет~Registrierung braucht Internet~Internet requis pour s'inscrire~El registro necesita internet~O registro precisa de internet~Rejestracja wymaga internetu
Нет связи с интернетом (%s)~No internet connection (%s)~Немає зв'язку з інтернетом (%s)~Keine Internetverbindung (%s)~Pas de connexion internet (%s)~Sin conexión a internet (%s)~Sem conexão com a internet (%s)~Brak połączenia z internetem (%s)
Лес~Forest~Ліс~Wald~Forêt~Bosque~Floresta~Las
Болото~Swamp~Болото~Sumpf~Marais~Pantano~Pântano~Bagno
Городок~Town~Містечко~Städtchen~Bourg~Pueblo~Vila~Miasteczko
Бой начнётся через %d с~Battle starts in %d s~Бій почнеться через %d с~Gefecht beginnt in %d s~Début du combat dans %d s~La batalla empieza en %d s~A batalha começa em %d s~Bitwa za %d s
Ваша команда~Your team~Ваша команда~Dein Team~Votre équipe~Tu equipo~Sua equipe~Twoja drużyna
Команда противника~Enemy team~Команда противника~Gegnerteam~Équipe ennemie~Equipo enemigo~Equipe inimiga~Drużyna przeciwnika
Противники~Opponents~Суперники~Gegner~Adversaires~Rivales~Adversários~Przeciwnicy
Враги идут волнами~Enemies arrive in waves~Вороги йдуть хвилями~Gegner kommen in Wellen~Les ennemis arrivent par vagues~Los enemigos llegan en oleadas~Os inimigos chegam em ondas~Wrogowie nadchodzą falami
артиллерия~artillery~артилерія~Artillerie~artillerie~artillería~artilharia~artyleria
артиллерия %s~artillery %s~артилерія %s~Artillerie %s~artillerie %s~artillería %s~artilharia %s~artyleria %s
колёсный танк~wheeled tank~колісний танк~Radpanzer~char à roues~carro de ruedas~tanque sobre rodas~czołg kołowy
колёсный танк %s~wheeled tank %s~колісний танк %s~Radpanzer %s~char à roues %s~carro de ruedas %s~tanque sobre rodas %s~czołg kołowy %s
Крепкая броня~Tough armour~Міцна броня~Starke Panzerung~Blindage robuste~Blindaje robusto~Blindagem robusta~Mocny pancerz
Мощный двигатель~Powerful engine~Потужний двигун~Starker Motor~Moteur puissant~Motor potente~Motor potente~Mocny silnik
Тяжёлое орудие~Heavy gun~Важка гармата~Schwere Kanone~Canon lourd~Cañón pesado~Canhão pesado~Ciężkie działo
Скорострельное орудие~Rapid-fire gun~Скорострільна гармата~Schnellfeuerkanone~Canon rapide~Cañón rápido~Canhão rápido~Szybkostrzelne działo
Зоркий экипаж~Sharp-eyed crew~Зіркий екіпаж~Scharfäugige Crew~Équipage vigilant~Tripulación alerta~Tripulação atenta~Bystra załoga
Манёвренная~Agile~Маневрена~Wendig~Maniable~Ágil~Ágil~Zwrotny
двухствольный тяжёлый танк~twin-gun heavy tank~двоствольний важкий танк~Doppelrohr-Panzer~char lourd bicanon~pesado de dos cañones~pesado de dois canhões~ciężki dwulufowy
двухствольный тяжёлый танк %s~twin-gun heavy tank %s~двоствольний важкий танк %s~Doppelrohr-Panzer %s~char lourd bicanon %s~pesado de dos cañones %s~pesado de dois canhões %s~ciężki dwulufowy %s
залп~salvo~залп~Salve~salve~salva~salva~salwa
по 1~single~по 1~einzeln~1 par 1~de 1 en 1~1 a 1~po 1
ОК~OK~ОК~OK~OK~OK~OK~OK
Залп из двух орудий~Firing both guns~Залп з двох гармат~Salve aus beiden Rohren~Salve des deux canons~Salva de los dos cañones~Salva dos dois canhões~Salwa z obu dział
Огонь по очереди~Alternating fire~Вогонь по черзі~Abwechselndes Feuer~Tir alterné~Fuego alterno~Fogo alternado~Ogień na zmianę
После залпа, с~After salvo, s~Після залпу, с~Nach Salve, s~Après salve, s~Tras salva, s~Após salva, s~Po salwie, s
Арта~SPG~Арта~SFL~Art.~Art.~Art.~Art.
КТ~WT~КТ~RP~CR~CR~CR~CK
По вам бьёт артиллерия!~Artillery is targeting you!~По вас б'є артилерія!~Artilleriebeschuss auf dich!~L'artillerie vous vise !~¡La artillería te apunta!~A artilharia mira em você!~Artyleria strzela w ciebie!
Двигайте прицел пальцем по карте~Drag your finger to move the sight~Рухайте приціл пальцем по карті~Zielkreuz mit dem Finger verschieben~Déplacez le viseur avec le doigt~Mueve la mira con el dedo~Mova a mira com o dedo~Przesuwaj celownik palcem po mapie
ПРИЦЕЛ~AIM~ПРИЦІЛ~ZIEL~VISER~MIRA~MIRA~CEL
Товары~Items~Товари~Waren~Articles~Artículos~Itens~Towary
%d зол.~%d gold~%d зол.~%d Gold~%d or~%d oro~%d ouro~%d zł.
Двойной опыт: ещё %d боёв~Double XP: %d more battles~Подвійний досвід: ще %d боїв~Doppelte EP: noch %d Gefechte~XP doublée : encore %d combats~XP doble: %d batallas más~XP em dobro: mais %d batalhas~Podwójne PD: jeszcze %d bitew
Сундук~Chest~Скриня~Truhe~Coffre~Cofre~Baú~Skrzynia
Большой сундук~Big chest~Велика скриня~Große Truhe~Grand coffre~Cofre grande~Baú grande~Duża skrzynia
Мешок серебра~Bag of silver~Мішок срібла~Sack Silber~Sac d'argent~Saco de plata~Saco de prata~Worek srebra
Склад серебра~Silver depot~Склад срібла~Silberlager~Dépôt d'argent~Almacén de plata~Depósito de prata~Skład srebra
Свободный опыт~Free XP~Вільний досвід~Freie EP~XP libre~XP libre~XP livre~Wolne PD
серебро и шанс на танк~silver and a chance of a tank~срібло і шанс на танк~Silber und Chance auf Panzer~argent et chance d'un char~plata y opción de tanque~prata e chance de tanque~srebro i szansa na czołg
больше наград и золото~bigger rewards and gold~більше нагород і золото~mehr Belohnungen und Gold~plus de récompenses et or~más premios y oro~mais prêmios e ouro~więcej nagród i złoto
20000 серебра~20000 silver~20000 срібла~20000 Silber~20000 d'argent~20000 de plata~20000 de prata~20000 srebra
100000 серебра~100000 silver~100000 срібла~100000 Silber~100000 d'argent~100000 de plata~100000 de prata~100000 srebra
2000 свободного опыта~2000 free XP~2000 вільного досвіду~2000 freie EP~2000 XP libre~2000 de XP libre~2000 de XP livre~2000 wolnych PD
на 5 боёв~for 5 battles~на 5 боїв~für 5 Gefechte~pour 5 combats~para 5 batallas~por 5 batalhas~na 5 bitew
Двойной опыт~Double XP~Подвійний досвід~Doppelte EP~XP doublée~XP doble~XP em dobro~Podwójne PD
Закрыть~Close~Закрити~Schließen~Fermer~Cerrar~Fechar~Zamknij
Дальность стрельбы, м~Firing range, m~Дальність стрільби, м~Schussweite, m~Portée de tir, m~Alcance de tiro, m~Alcance de tiro, m~Zasięg strzału, m
Радиус взрыва, м~Blast radius, m~Радіус вибуху, м~Explosionsradius, m~Rayon d'explosion, m~Radio de explosión, m~Raio da explosão, m~Promień wybuchu, m
Внизу ветки: премиум (жёлтые) и коллекционные (синие). Листайте пальцем во все стороны~At the bottom: premium (yellow) and collector (blue). Swipe in any direction~Унизу гілки: преміум (жовті) та колекційні (сині). Гортайте в усі боки~Unten: Premium (gelb) und Sammler (blau). In alle Richtungen wischen~En bas : premium (jaune) et collection (bleu). Balayez dans tous les sens~Abajo: premium (amarillo) y coleccionables (azul). Desliza en cualquier dirección~Embaixo: premium (amarelo) e colecionáveis (azul). Deslize em qualquer direção~Na dole: premium (żółte) i kolekcjonerskie (niebieskie). Przesuwaj w każdą stronę
Подождите...~Please wait...~Зачекайте...~Bitte warten...~Patientez...~Espera...~Aguarde...~Czekaj...
Аккаунт сохраняется в интернете. Не берите пароль от почты или соцсетей.~Your account is saved online. Don't reuse your email or social media password.~Акаунт зберігається в інтернеті. Не беріть пароль від пошти чи соцмереж.~Dein Konto wird online gespeichert. Nutze nicht dein E-Mail- oder Social-Passwort.~Compte sauvegardé en ligne. N'utilisez pas le mot de passe de votre e-mail ou réseau social.~Tu cuenta se guarda en línea. No uses la contraseña de tu correo o redes sociales.~Sua conta é salva online. Não use a senha do e-mail ou das redes sociais.~Konto jest zapisywane online. Nie używaj hasła do poczty ani mediów społecznościowych.
барабан~autoloader~барабан~Trommel~barillet~cargador~tambor~magazynek
барабан: %d~autoloader: %d~барабан: %d~Trommel: %d~barillet : %d~cargador: %d~tambor: %d~magazynek: %d
"""

TR = Translator()


TR.names = {c["name"] for c in ALL if c["name"] != "Колосс"}


class Game:
    def __init__(self):
        self.selling = None  # танк, продажу которого нужно подтвердить
        self.scheme = False  # в ангаре вместо характеристик показана компоновка
        self.ptab, self.rtab, self.tsort, self.page = "main", "recent", "tier", 0
        self.replay, self.dt = None, 0.03
        self.table_back = pygame.Surface((920, 376), pygame.SRCALPHA)
        self.table_back.fill((14, 18, 14, 205))
        self.row_back = pygame.Surface((920, 70), pygame.SRCALPHA)
        self.row_back.fill((14, 18, 14, 205))
        try:
            pygame.mixer.pre_init(Audio.RATE, -16, 1, 1024)
        except pygame.error:
            pass
        pygame.init()
        try:
            pygame.display.set_icon(make_logo(64))
        except pygame.error:
            pass
        self.screen = self.open_screen()
        self.canvas = pygame.Surface((W, H)).convert()
        self.clock = pygame.time.Clock()
        self.fonts, self.text_cache, self.rot_cache, self.sprites = {}, {}, {}, {}
        self.gear_page = 0
        self.thumbs, self.cards, self.bigs = {}, {}, {}
        self.icons = {}
        self.cards, self.snapshot = {}, None
        self.pictures, self.pick = {}, "avatars"
        self.logo = make_logo(72).convert_alpha()
        self.profile_veil = pygame.Surface((W, H)).convert()
        self.profile_veil.fill((8, 12, 20))
        self.profile_veil.set_alpha(90)
        self.cell_back = pygame.Surface((220, 86)).convert()
        self.cell_back.fill((10, 14, 22))
        self.cell_back.set_alpha(150)
        global ACCOUNTS
        ACCOUNTS = self.accounts = Accounts()
        TR.set(self.accounts.data.get("lang", "en"))
        self.caption()
        self.lang_back = "login"
        self.save = self.accounts.save() if self.accounts.current else upgrade_save()
        self.draw_loading()
        self.audio = Audio()
        self.audio.sound_on, self.audio.music_on = self.save["sound"], self.save["music"]
        self.veil = pygame.Surface((W, H)).convert()
        self.veil.set_alpha(160)
        self.discs = {}
        self.panels = {}
        self.speed_box = pygame.Surface((76, 42), pygame.SRCALPHA)
        pygame.draw.rect(self.speed_box, (12, 16, 14, 120), self.speed_box.get_rect(), border_radius=8)
        self.speed_box = self.speed_box.convert_alpha()
        self.away, self.notice = [], None
        self.pass_page = None
        self.times = [0.0, 0.0, 0.0]  # мс: расчёты, рисование, вывод на экран
        self.state = "menu"
        self.battle = None
        self.view = BY_ID[self.save["tank_id"]]
        self.nation = CLASSES[self.view]["nation"]
        self.dts = []
        self.stick = [0.0, 0.0]
        self.fingers = {}
        self.clicked = []
        self.anim = 0.0
        self.aimed = -99.0
        self.scroll = self.scroll_y = 0.0
        self.tab = 0
        self.sel = None
        self.shop_tab = 0
        self.shop_scroll, self.shop_speed, self.shop_max, self.confirm, self.bought = 0.0, 0.0, 0, None, None
        self.loot = None
        self.form = None
        self.note = ""
        self.page = 0
        if not self.accounts.current:
            self.state = "login"
        if os.path.exists("/system/build.prop"):
            pygame.key.stop_text_input()  # на телефоне своя клавиатура в игре
        self.running = True

    def open_screen(self):
        """Кадр всегда растягивает видеочип. Программное растягивание даёт на телефоне 10-15 FPS,
        поэтому вертикально лежащий телефон больше не причина переходить на него."""
        def make(size):
            flags = pygame.SCALED | pygame.FULLSCREEN
            try:
                return pygame.display.set_mode(size, flags, vsync=1)
            except (pygame.error, TypeError):
                return pygame.display.set_mode(size, flags)

        self.gpu = True
        if FAST_SCREEN:
            try:
                screen = make((W, H))
                if os.path.exists("/system/build.prop"):
                    for _ in range(30):  # даём телефону секунду-полторы повернуть экран
                        pygame.event.pump()
                        ww, wh = pygame.display.get_window_size()
                        if ww >= wh:
                            break
                        pygame.time.wait(50)
                    else:  # остался вертикальным: тот же быстрый режим с повёрнутым кадром
                        pygame.display.quit()
                        pygame.display.init()
                        screen = make((H, W))
                return screen
            except (pygame.error, AttributeError):
                pygame.display.quit()
                pygame.display.init()
        self.gpu = False
        return pygame.display.set_mode((0, 0), pygame.FULLSCREEN)

    def caption(self):
        pygame.display.set_caption(TR("Стальной Овраг"))

    def set_lang(self, code):
        TR.set(code)
        self.accounts.data["lang"] = TR.lang
        self.accounts.write()
        self.text_cache.clear()
        self.cards.clear()
        self.caption()

    def open_lang(self):
        self.lang_back = self.state
        self.go("lang")

    def lang(self):
        """экран выбора языка"""
        s = self.canvas
        s.fill((34, 40, 34))
        self.header_back("ЯЗЫК")
        for n, (code, name) in enumerate(LANGS):
            if self.button((60 + n % 2 * 430, 96 + n // 2 * 96, 410, 78), name, 44, TR.lang == code, raw=True):
                self.set_lang(code)
                self.go(self.lang_back)
                break

    def draw_loading(self):
        self.canvas.fill((34, 40, 34))
        self.canvas.blit(make_logo(150), (W / 2 - 75, 40))
        self.text(self.canvas, "СТАЛЬНОЙ ОВРАГ", 72, (W / 2, H / 2 - 30), (240, 214, 90))
        self.text(self.canvas, "Загрузка...", 30, (W / 2, H / 2 + 40))
        self.present()

    def text(self, surf, msg, size, pos, color=(245, 245, 235), anchor="center", maxw=None, raw=False):
        key = (msg, size, color, maxw, raw)
        img = self.text_cache.get(key)
        if img is None:
            font = self.fonts.get(size)
            if font is None:
                font = self.fonts[size] = pygame.font.Font(None, size)
            shown = msg if raw else TR(msg)
            small = size
            while maxw and small > 13 and font.size(shown)[0] > maxw:  # длинный перевод уменьшается
                small -= 1
                font = self.fonts.get(small)
                if font is None:
                    font = self.fonts[small] = pygame.font.Font(None, small)
            front = font.render(shown, True, color)
            img = pygame.Surface((front.get_width() + 2, front.get_height() + 2), pygame.SRCALPHA)
            img.blit(font.render(shown, True, (16, 16, 16)), (2, 2))
            img.blit(front, (0, 0))
            img = img.convert_alpha()
            while len(self.text_cache) >= 700:
                del self.text_cache[next(iter(self.text_cache))]
            self.text_cache[key] = img
        rect = img.get_rect()
        setattr(rect, anchor, (int(pos[0]), int(pos[1])))
        surf.blit(img, rect)

    def thumb(self, cls, color, marks, width, height):
        """уменьшенный танк для меню: готовится один раз, а не на каждом кадре"""
        key = (cls, color, marks, width, height)
        art = self.thumbs.get(key)
        if art is None:
            hull, tur = self.base_sprite(cls, color, marks)
            both = hull.copy()
            both.blit(tur, (0, 0))
            both = both.subsurface(both.get_bounding_rect())
            zoom = min(width / both.get_width(), height / both.get_height())
            art = self.thumbs[key] = smooth_zoom(both, zoom).convert_alpha()
        return art

    def base_sprite(self, cls, color, marks=0):
        key = (cls, color, marks)
        if key not in self.sprites:
            self.sprites[key] = make_sprites(ALL[cls], color, marks)
        return self.sprites[key]

    def sprite(self, cls, color, part, angle, marks=0):
        """повёрнутая картинка, обрезанная по краям танка, и её смещение от центра"""
        step = int(round(math.degrees(angle) / 5)) % 72
        key = (cls, color, part, step, marks)
        item = self.rot_cache.pop(key, None)
        if item is None:
            turned = pygame.transform.rotozoom(self.base_sprite(cls, color, marks)[part], -step * 5, 1)
            rect = turned.get_bounding_rect()
            img = turned.subsurface(rect).convert_alpha()
            img.set_alpha(255, pygame.RLEACCEL)  # прозрачные и сплошные участки выводятся быстро
            item = img, rect.x - turned.get_width() // 2, rect.y - turned.get_height() // 2
            while len(self.rot_cache) >= 1800:  # выбрасываются только самые давние
                del self.rot_cache[next(iter(self.rot_cache))]
        self.rot_cache[key] = item
        return item

    # -- экран
    def layout(self):
        sw, sh = self.screen.get_size()
        portrait = sh > sw
        cw, ch = (H, W) if portrait else (W, H)
        s = min(sw / cw, sh / ch)
        dw, dh = int(cw * s), int(ch * s)
        return portrait, s, (sw - dw) // 2, (sh - dh) // 2, dw, dh

    def to_canvas(self, x, y):
        portrait, s, ox, oy, _, _ = self.layout()
        rx, ry = (x - ox) / s, (y - oy) / s
        return (ry, H - rx) if portrait else (rx, ry)

    def present(self):
        self.screen = pygame.display.get_surface()
        if self.screen.get_size() == (W, H):
            self.screen.blit(self.canvas, (0, 0))
        elif self.gpu:  # быстрый режим с вертикальным экраном
            self.screen.blit(pygame.transform.rotate(self.canvas, -90), (0, 0))
        else:
            portrait, _, ox, oy, dw, dh = self.layout()
            img = pygame.transform.rotate(self.canvas, -90) if portrait else self.canvas
            if ox or oy:
                self.screen.fill((0, 0, 0))
            pygame.transform.scale(img, (dw, dh), self.screen.subsurface((ox, oy, dw, dh)))
        pygame.display.flip()

    # -- касания
    def go(self, state):
        self.state = state
        self.loot = None
        self.clicked = []
        self.fingers.clear()

    def down(self, fid, pos):
        f = {"start": pos, "pos": pos, "role": None, "moved": False}
        self.fingers[fid] = f
        self.shop_speed = 0.0
        if self.lists():  # здесь нажатие засчитывается при отпускании, чтобы можно было листать
            return
        self.clicked.append(pos)
        if self.state != "battle" or self.battle.result is not None:
            return
        x, y = pos
        b = self.battle
        if b.intro > 0:  # бой ещё не начался
            return
        if b.arty_map:
            self.arty_touch(f, pos)
            return
        slot = 0
        for key in b.gear:  # кнопки снаряжения
            if not GEAR[key][3]:
                continue
            if math.hypot(x - GEAR_AT[slot][0], y - GEAR_AT[slot][1]) < 43:
                f["role"] = "gear"
                b.use_gear(key)
                return
            slot += 1
        if math.hypot(x - STICK_AT[0], y - STICK_AT[1]) < STICK_R + 55 \
                and not any(o["role"] == "move" for o in self.fingers.values()):
            f["role"], f["start"] = "move", STICK_AT
            return
        for role, (bx, by), rad in BUTTONS:
            if math.hypot(x - bx, y - by) < rad and not (role == "skill" and b.mode != "revive") \
                    and not (role == "sight" and b.player.spec["kind"] != "a"
                             and not b.player.spec.get("double")):
                f["role"] = role
                if role == "fire":
                    self.shoot()
                elif role == "sight":  # у арты это прицел, у двухствольного переключатель огня
                    if b.player.spec.get("double"):
                        b.toggle_salvo()
                    else:
                        b.open_arty_map()
                elif role == "skill":
                    b.use_skill(b.player)
                else:
                    b.next_ammo()
                return
        if x >= W / 2 and not any(o["role"] == "aim" for o in self.fingers.values()):
            f["role"] = "aim"

    def lists(self):
        return self.state == "tree" or (self.state == "shop" and self.shop_tab == 2)

    def drag(self, fid, pos):
        f = self.fingers.get(fid)
        if not f:
            return
        if math.hypot(pos[0] - f["start"][0], pos[1] - f["start"][1]) > 14:
            f["moved"] = True
        if self.state == "tree" and f["moved"]:
            self.scroll -= pos[0] - f["pos"][0]
            self.scroll_y -= pos[1] - f["pos"][1]
        if self.state == "shop" and self.shop_tab == 2 and f["moved"] and not self.loot:
            self.scroll_shop(f["pos"][1] - pos[1])
            self.shop_speed = f["pos"][1] - pos[1]
            self.confirm = self.bought = None
        if f["role"] == "arty" and f["moved"]:  # прицел едет за пальцем
            b = self.battle
            if b.arty_map:
                k = 1.0 / SIGHT_ZOOM  # прицел движется ровно вместе с пальцем
                b.set_aim(b.arty_aim[0] + (pos[0] - f["pos"][0]) * k, b.arty_aim[1] + (pos[1] - f["pos"][1]) * k)
        f["pos"] = pos

    def up(self, fid):
        # отпускание пальца никогда не стреляет: огонь только кнопкой
        f = self.fingers.pop(fid, None)
        if f and f["role"] in ("aim", None) and not f["moved"] and self.state == "battle" \
                and self.battle.result is None and not self.battle.arty_map:
            self.battle.tap_lock(*f["start"])
        if f and f["role"] == "arty" and not f["moved"] and self.state == "battle" and self.battle.arty_map:
            b = self.battle  # короткое касание ставит прицел в эту точку
            b.set_aim(b.origin[0] + f["pos"][0] / SIGHT_ZOOM, b.origin[1] + f["pos"][1] / SIGHT_ZOOM)
        if f and self.lists() and not f["moved"]:
            self.clicked.append(f["pos"])

    def arty_touch(self, f, pos):
        b = self.battle
        if math.hypot(pos[0] - FIRE_AT[0], pos[1] - FIRE_AT[1]) < 68:
            b.fire_arty(b.player, *b.arty_aim)
        elif math.hypot(pos[0] - AMMO_AT[0], pos[1] - AMMO_AT[1]) < 44:
            b.next_ammo()
        elif pygame.Rect(ARTY_CLOSE).collidepoint(pos):
            b.arty_map = False
        elif not any(o["role"] == "arty" for o in self.fingers.values()):
            f["role"] = "arty"
        self.clicked = []

    def arty_screen(self):
        """кнопки и подсказки поверх прицела"""
        s, b = self.canvas, self.battle
        p = b.player
        self.text(s, "Двигайте прицел пальцем по карте", 22, (W / 2, H - 20), (240, 214, 90))
        ready = p.cool <= 0
        self.round_button(FIRE_AT, 64, (200, 80, 50), ready, 1 - p.cool / max(p.total, 0.1),
                          "ОГОНЬ" if ready else "%.1f" % p.cool)
        self.round_button(AMMO_AT, 42, ((130, 130, 110), (50, 130, 170), (190, 100, 40))[b.ammo], True, 0,
                          ("обыч.", "брон.", "фугас")[b.ammo], str(b.stock[b.ammo]))
        if p.drum:
            self.drum_icons(p.loaded or (p.drum if ready else 0), p.drum)
        pygame.draw.rect(s, (70, 86, 66), ARTY_CLOSE, border_radius=10)
        self.text(s, "Закрыть", 24, pygame.Rect(ARTY_CLOSE).center, maxw=ARTY_CLOSE[2] - 8)
        self.text(s, "%d / %d" % (p.hp, p.maxhp), 20, (64, 40), (140, 230, 150), maxw=120)

    def shoot(self):
        b = self.battle
        manual = self.anim - self.aimed < 4 or any(f["role"] == "aim" for f in self.fingers.values())
        if b.lock or self.save["autoaim"] and not manual:
            b.auto_aim()
        else:
            b.fire(b.player)

    def back(self):
        if self.state == "battle" and self.battle.arty_map:
            self.battle.arty_map = False
        elif self.state == "battle":
            if self.battle.result is not None:
                self.go("menu")
            else:  # из идущего боя выйти можно только после гибели
                self.leave_battle()
        elif self.state == "form":
            self.go(self.form["back"])
        elif self.state == "lang":
            self.go(self.lang_back)
        elif self.state == "replay":
            self.replay = None
            self.go("profile")
        elif self.state in ("menu", "login"):
            self.running = False
        else:
            self.go("menu")

    def events(self):
        self.clicked = []
        for e in pygame.event.get():
            if e.type == pygame.QUIT:
                self.running = False
            elif e.type in (pygame.FINGERDOWN, pygame.FINGERMOTION, pygame.FINGERUP):
                sw, sh = self.screen.get_size()
                pos = self.to_canvas(e.x * sw, e.y * sh)
                if e.type == pygame.FINGERDOWN:
                    self.down(e.finger_id, pos)
                elif e.type == pygame.FINGERMOTION:
                    self.drag(e.finger_id, pos)
                else:
                    self.drag(e.finger_id, pos)
                    self.up(e.finger_id)
            elif e.type == pygame.MOUSEBUTTONDOWN and e.button == 1 and not getattr(e, "touch", False):
                self.down("mouse", self.to_canvas(*e.pos))
            elif e.type == pygame.MOUSEMOTION and not getattr(e, "touch", False):
                self.drag("mouse", self.to_canvas(*e.pos))
            elif e.type == pygame.MOUSEBUTTONUP and e.button == 1 and not getattr(e, "touch", False):
                self.up("mouse")
            elif e.type == pygame.MOUSEWHEEL and self.state == "shop" and self.shop_tab == 2:
                self.scroll_shop(-e.y * 70)
            elif e.type == pygame.TEXTINPUT and self.state == "form":
                for ch in e.text:
                    self.type_char(ch)
            elif e.type == pygame.KEYDOWN:
                if e.key in (pygame.K_ESCAPE, getattr(pygame, "K_AC_BACK", -1)):
                    self.back()
                elif self.state == "form":
                    if e.key == pygame.K_BACKSPACE:
                        self.erase()
                    elif e.key == pygame.K_RETURN:
                        self.submit()
                elif self.state == "battle" and self.battle.intro <= 0:
                    b = self.battle
                    if e.key == pygame.K_SPACE:
                        self.shoot()
                    elif e.key == pygame.K_q:
                        b.next_ammo()
                    elif e.key in (pygame.K_r, pygame.K_f, pygame.K_e):
                        n = (pygame.K_r, pygame.K_f, pygame.K_e).index(e.key)
                        if n < len(b.gear):
                            b.use_gear(b.gear[n])

    def controls(self):
        move, aim = [0.0, 0.0], None
        for f in self.fingers.values():
            dx, dy = f["pos"][0] - f["start"][0], f["pos"][1] - f["start"][1]
            d = math.hypot(dx, dy)
            if f["role"] == "move" and d > 12:
                k = min(1, d / 52) / d
                move = [dx * k, dy * k]
            elif f["role"] == "aim" and d > 30:
                aim = math.atan2(dy, dx)
                self.aimed = self.anim
        keys = pygame.key.get_pressed()
        kx = keys[pygame.K_d] - keys[pygame.K_a]
        ky = keys[pygame.K_s] - keys[pygame.K_w]
        if kx or ky:
            d = math.hypot(kx, ky)
            move = [kx / d, ky / d]
        return move, aim

    # -- элементы меню
    def status_panel(self, keys, levels, cell, height):
        cached = self.panels.get((keys, levels))
        if cached is not None:
            return cached
        img = pygame.Surface((cell * len(keys) + 8, height), pygame.SRCALPHA)
        pygame.draw.rect(img, (12, 16, 14, 120), img.get_rect(), border_radius=8)
        for n, (key, level) in enumerate(zip(keys, levels)):
            box = pygame.Rect(6 + n * cell, 3, cell - 4, height - 6)
            if level:
                pygame.draw.rect(img, ((0, 0, 0), (232, 190, 30, 215), (214, 52, 40, 225))[level], box, border_radius=6)
            draw_part(img, key, box.centerx, box.centery, (30, 26, 16) if level == 1 else (235, 238, 225))
        self.panels[(keys, levels)] = img = img.convert_alpha()
        return img

    def button(self, rect, label, size=30, active=False, enabled=True, sub=None, raw=False):
        r = pygame.Rect(rect)
        col = (190, 146, 52) if active else (70, 86, 66) if enabled else (54, 56, 52)
        pygame.draw.rect(self.canvas, col, r, border_radius=10)
        pygame.draw.rect(self.canvas, (200, 204, 180), r, 2, border_radius=10)
        if sub:
            self.text(self.canvas, label, size, (r.centerx, r.centery - 11), maxw=r.w - 10, raw=raw)
            self.text(self.canvas, sub, 20, (r.centerx, r.centery + 15), (222, 222, 205), maxw=r.w - 10)
        else:
            self.text(self.canvas, label, size, r.center, maxw=r.w - 10, raw=raw)
        hit = enabled and any(r.collidepoint(p) for p in self.clicked)
        if hit:
            self.clicked = []
        return hit

    def my_color(self, cls):
        camo = self.save["camo"]
        return NATIONS[CLASSES[cls]["nation"]][1] if camo == 0 else camo_color(camo)

    def big_tank(self, cls, pos, zoom):
        key = (cls, self.my_color(cls), self.save["marks"].get(CLASSES[cls]["id"], 0))
        big = self.bigs.get(key)
        if big is None:
            hull, tur = make_sprites(ALL[cls], key[1], key[2], 3)
            hull.blit(tur, (0, 0))
            self.bigs.clear()  # крупная картинка нужна только одна
            big = self.bigs[key] = hull.subsurface(hull.get_bounding_rect()).copy()
        big = pygame.transform.rotozoom(big, math.sin(self.anim * 0.6) * 25 - 15, zoom / 3)
        self.canvas.blit(big, big.get_rect(center=pos))

    def menu(self):
        s, save = self.canvas, self.save
        s.fill((34, 40, 34))
        self.text(s, "СТАЛЬНОЙ ОВРАГ", 72, (W / 2 + 70, 56), (240, 214, 90))
        s.blit(self.logo, (W / 2 - 250, 20))
        level = int(math.sqrt(save["xp"] / 500)) + 1
        self.text(s, "Уровень игрока %d    Серебро: %d    Золото: %d    Победы: %d из %d"
                  % (level, save["silver"], save["gold"], save["wins"], save["battles"]), 26, (W / 2, 106))
        card = pygame.Rect(12, 10, 196, 74)
        pygame.draw.rect(s, (70, 86, 66), card, border_radius=12)
        pygame.draw.rect(s, (232, 196, 90), card, 2, border_radius=12)
        s.blit(self.picture("avatars", save["avatar"], 62), (18, 16))
        self.text(s, self.accounts.current, 25 if len(self.accounts.current) > 9 else 30, (86, 34), anchor="midleft", maxw=110, raw=True)
        self.text(s, "Профиль >", 23, (86, 62), (240, 214, 90), "midleft")
        if any(card.collidepoint(q) for q in self.clicked):
            self.clicked = []
            self.go("profile")
        if self.button((40, 132, 360, 84), "В БОЙ!", 62, active=True):
            self.go("play")
        if self.button((40, 226, 360, 72), "Ангар и прокачка", 38,
                       sub="Танки: %d из %d" % (len(save["garage"]), len(CLASSES))):
            self.open_tree(BY_ID[save["tank_id"]])
        q = refresh_quests(save)
        ready = len(self.ready_chests(q)) + save["chests"]
        if self.button((40, 308, 176, 72), "Задания", 34, ready > 0,
                       sub="сундуки: %d" % ready if ready else "%d из %d" % (len(quests_done(q, QUESTS)), len(QUESTS))):
            self.go("quests")
        rewards = q["level"] - len(q["pass_taken"])
        if self.button((224, 308, 176, 72), "Батл пасс", 34, rewards > 0,
                       sub="наград: %d" % rewards if rewards else "уровень %d" % q["level"]):
            self.pass_page = None
            self.go("pass")
        if self.button((40, 390, 176, 66), "Награды", 34, sub="%d из %d" % (len(save["awards"]), len(AWARDS))):
            self.go("awards")
        if self.button((224, 390, 176, 66), "Магазин", 34, sub="танки и товары"):
            self.go("shop")
        i = BY_ID[save["tank_id"]]
        spec = CLASSES[i]
        self.big_tank(i, (680, 265), 1.9)
        self.text(s, spec["name"] + (" (в бою)" if self.locked_tank(save["tank_id"]) else ""), 48, (680, 385),
                  (240, 214, 90))
        self.text(s, "%s, %s, уровень %s" % (NATIONS[spec["nation"]][0], spec["role"], ROMAN[spec["tier"]]),
                  26, (680, 418))
        if self.button((520, 448, 200, 56), "Настройки", 32):
            self.go("settings")
        if self.button((740, 448, 180, 56), "Выход", 32):
            self.running = False

    # -- прокачка
    def spend_xp(self, tid, amount):
        save = self.save
        own = save["tank_xp"].get(tid, 0)
        if own + save["free_xp"] < amount:
            return False
        take = min(own, amount)
        save["tank_xp"][tid] = own - take
        save["free_xp"] -= amount - take
        return True

    def open_tree(self, i):
        self.nation = CLASSES[i]["nation"]
        self.scroll = (CLASSES[i]["tier"] - 3) * 170.0
        self.scroll_y = tree_rows(self.nation)[tree_row(CLASSES[i])] - 290.0
        self.go("tree")

    def tree(self):
        s, save = self.canvas, self.save
        s.fill((34, 40, 34))
        self.scroll = clamp(self.scroll, 0, 10 * 170 - W + 10)
        left = 10 - int(self.scroll)
        rows = tree_rows(self.nation)
        tiers = [c["tier"] for c in CLASSES if c["nation"] == self.nation and c["cat"]]
        bottom = rows["x"] + 64 + 70 * (max(tiers.count(t) for t in tiers) - 1)
        self.scroll_y = clamp(self.scroll_y, 0, bottom - 500)
        top = -int(self.scroll_y)
        places = {}
        for i, c in enumerate(CLASSES):
            if c["nation"] == self.nation:
                y = rows[tree_row(c)] + top
                x = left + (c["tier"] - 1) * 170
                while any(v[:2] == (x, y) for v in places.values()):  # вторая особая машина того же уровня — ниже
                    y += 70
                places[c["id"]] = (x, y, i)
        for tid, (x, y, i) in places.items():
            parent = CLASSES[i]["parent"]
            if parent:
                px, py, _ = places[parent]
                color = (240, 214, 90) if tid in save["researched"] else (120, 126, 108)
                pygame.draw.line(s, color, (px + 150, py + 32), (x, y + 32), 4)
        clicked = self.clicked
        self.clicked = [c for c in clicked if 142 < c[1] < 508]  # под шапкой карточки не нажимаются
        for tid, (x, y, i) in places.items():
            if not (-160 < x < W and 70 < y < 520):
                continue
            state, on = self.tank_state(CLASSES[i])
            if self.tank_card((x, y, 150, 64), i, state, save["tank_id"] == tid, on):
                self.open_tank(i)
        if self.state != "tree":
            return
        self.clicked = clicked
        s.fill((34, 40, 34), (0, 0, W, 144))
        s.fill((34, 40, 34), (0, 508, W, H - 508))
        for tier in range(1, 11):
            self.text(s, ROMAN[tier], 30, (left + 75 + (tier - 1) * 170, 128), (240, 214, 90))
        self.header("ПРОКАЧКА")
        for n, (name, _) in enumerate(NATIONS):
            if self.button((8 + n * 119, 66, 113, 44), name, 26, self.nation == n):
                self.nation = n
        self.text(s, "Внизу ветки: премиум (жёлтые) и коллекционные (синие). Листайте пальцем во все стороны", 20,
                  (W / 2, 529), maxw=940)
        s.fill((80, 86, 72), (180, 514, 600, 4))
        s.fill((240, 214, 90), (180 + int(self.scroll / 1700 * 600), 513, int(W / 1700 * 600), 6))

    def tank_state(self, c):
        save, tid = self.save, c["id"]
        if tid in save["garage"]:
            return ("выбран" if save["tank_id"] == tid else "элитный" if is_elite(save, tid) else "в ангаре"), True
        if c["cat"] == "premium":
            return "%d золота" % PREMIUM_GOLD[c["tier"]], True
        if c["cat"] == "collector":
            return "%d золота" % COLLECTOR_GOLD[c["tier"]], True
        if tid in save["researched"]:
            return "купить: %d" % TIER_PRICE[c["tier"]], True
        if c["parent"] in save["garage"]:
            return "опыт: %d" % TIER_XP[c["tier"]], True
        return "закрыт", False

    def draw_card(self, s, i, state, active, on, color, marks):
        c = CLASSES[i]
        r = s.get_rect()
        cat = c["cat"]
        col = {"premium": (204, 162, 28), "collector": (36, 92, 190)}.get(cat, (70, 86, 66) if on else (52, 56, 50))
        pygame.draw.rect(s, col, r, border_radius=8)
        edge = (255, 255, 255) if cat else (245, 210, 90)
        pygame.draw.rect(s, edge if active else (150, 156, 130), r, 3 if active else 1, border_radius=8)
        hull, tur = self.base_sprite(i, color, marks)
        both = hull.copy()
        both.blit(tur, (0, 0))
        icon = smooth_zoom(both, 46 / hull.get_width() * 1.75)
        s.blit(icon, icon.get_rect(center=(r.centerx + 8, r.centery - 6)))
        self.text(s, ROMAN[c["tier"]], 22, (r.x + 6, r.y + 11), (255, 255, 255) if cat else (240, 214, 90), "midleft")
        self.text(s, c["short"], 18, (r.right - 6, r.y + 10), (255, 255, 255) if cat else (190, 200, 170),
                  "midright")
        self.text(s, c["name"], 23, (r.x + 6, r.bottom - 24), anchor="midleft")
        self.text(s, state, 19, (r.right - 6, r.bottom - 9), (255, 255, 255) if cat else (210, 215, 200), "midright")

    def tank_card(self, rect, i, state, active=False, on=True):
        """карточка танка: уровень, силуэт, название и состояние"""
        r = pygame.Rect(rect)
        color, marks = self.my_color(i), self.save["marks"].get(CLASSES[i]["id"], 0)
        key = (i, state, active, on, color, marks, r.size, TR.lang)
        card = self.cards.get(key)
        if card is None:
            card = pygame.Surface(r.size).convert()
            card.fill((34, 40, 34))  # цвет фона дерева за скруглёнными углами
            self.draw_card(card, i, state, active, on, color, marks)
            card.set_colorkey((34, 40, 34))
            while len(self.cards) >= 400:
                del self.cards[next(iter(self.cards))]
            self.cards[key] = card
        self.canvas.blit(card, r)
        hit = any(r.collidepoint(p) for p in self.clicked)
        if hit:
            self.clicked = []
        return hit

    def open_tank(self, i):
        self.view, self.tab = i, 0
        self.sel = ("tank", CLASSES[i]["id"])
        self.go("hangar")

    def header(self, title):
        if self.state != "tree":
            self.canvas.fill((34, 40, 34))
        self.text(self.canvas, title, 52, (W / 2, 36), (240, 214, 90))
        if self.state in ("tree", "hangar", "play", "shop", "quests"):
            self.text(self.canvas, "Серебро: %d" % self.save["silver"], 24, (W - 14, 16), (220, 225, 230), "midright")
            self.text(self.canvas, "Золото: %d" % self.save["gold"], 24, (W - 14, 36), (240, 210, 90), "midright")
            self.text(self.canvas, "Своб. опыт: %d" % self.save["free_xp"], 22, (W - 14, 56), (150, 220, 150),
                      "midright")
            self.text(self.canvas, "Жетоны: %d" % self.save["tokens"], 22, (W - 14, 74), (130, 215, 235),
                      "midright")
        if self.button((14, 12, 140, 48), "< Назад", 30):
            self.back()

    def xp_for(self, tid):
        return self.save["tank_xp"].get(tid, 0) + self.save["free_xp"]

    def hangar(self):
        s, save = self.canvas, self.save
        spec = CLASSES[self.view]
        tid = spec["id"]
        if not self.sel:
            self.sel = ("tank", tid)
        if self.sel != ("tank", self.selling):
            self.selling = None
        s.fill((34, 40, 34))
        self.header("")
        if self.button((164, 12, 110, 48), "Ветка", 30):
            self.open_tree(self.view)
        self.text(s, "%s / %s" % (spec["name"], "прокачка"), 34, (290, 26), (240, 214, 90), "midleft")
        extra = ", %s: свободка и серебро x%s" % (CAT_NAME[spec["cat"]], CAT_BONUS[spec["cat"]]) if spec["cat"] else \
            ", элитный" if is_elite(save, tid) else ""
        marks = ""
        if tid in save["moe"]:
            marks = "   отметка %.2f%%" % save["moe"][tid]
        self.text(s, "%s, %s %s%s" % (NATIONS[spec["nation"]][0], spec["role"], ROMAN[spec["tier"]], extra), 21,
                  (290, 50), anchor="midleft")
        self.text(s, "Опыт танка: %d%s" % (save["tank_xp"].get(tid, 0), marks), 24, (12, 80), (150, 220, 150),
                  "midleft")
        for n in range(save["marks"].get(tid, 0)):
            draw_symbol(s, spec["nation"], 400 + n * 24, 80, 9)

        if self.tab == 0:
            self.module_tree(spec)
        else:
            (self.tab_equip, self.tab_crew, self.tab_camo, self.tab_gear,
             self.tab_ammo)[self.tab - 1](spec, tid in save["garage"])
        self.stat_panel(spec)
        for n, name in enumerate(("Модули", "Оборудование", "Экипаж", "Окраска", "Снаряжение", "Боезапас")):
            if self.button((5 + n * 107, 478, 103, 52), name, 20, self.tab == n):
                self.tab = n
        self.action_bar(spec)

    def tab_gear(self, spec, have):
        s, save = self.canvas, self.save
        chosen = save["gear"]
        self.text(s, "Снаряжение: выбрано %d из %d" % (len(chosen), GEAR_SLOTS), 28, (322, 112), (240, 214, 90))
        self.text(s, "Цена в серебре за применение; «весь бой» платится в начале боя", 18, (322, 136),
                  (190, 200, 180), maxw=620)
        keys = list(GEAR)
        for n, key in enumerate(keys[self.gear_page * 10:self.gear_page * 10 + 10]):
            name, _, price, cool, about = GEAR[key]
            r = pygame.Rect(8 + n % 2 * 318, 152 + n // 2 * 57, 312, 53)
            on = key in chosen
            pygame.draw.rect(s, (150, 116, 44) if on else (58, 72, 58), r, border_radius=9)
            pygame.draw.rect(s, (240, 214, 90) if on else (130, 140, 120), r, 2, border_radius=9)
            self.text(s, name, 23, (r.x + 10, r.y + 16), anchor="midleft", maxw=236)
            have = save["stock"].get(key, 0)
            self.text(s, "×%d" % have if have else str(price), 23, (r.right - 10, r.y + 16),
                      (150, 220, 150) if have else (210, 225, 240), "midright")
            self.text(s, about, 17, (r.x + 10, r.y + 39), (222, 222, 205), "midleft",
                      maxw=214 if not cool else 292)
            if not cool:
                self.text(s, "весь бой", 17, (r.right - 10, r.y + 39), (150, 220, 150), "midright", maxw=80)
            if any(r.collidepoint(c) for c in self.clicked):
                self.clicked = []
                if on:
                    chosen.remove(key)
                else:
                    del chosen[:max(0, len(chosen) - GEAR_SLOTS + 1)]
                    chosen.append(key)
                store_save()
        if self.button((222, 438, 200, 36), "Ещё >" if self.gear_page == 0 else "< Назад", 24):
            self.gear_page = 1 - self.gear_page

    def tab_ammo(self, spec, have):
        s, save, tid = self.canvas, self.save, spec["id"]
        load = save["load"].get(tid, list(DEFAULT_LOAD))
        price = AP_PRICE * spec["tier"]
        self.text(s, "Боезапас: %d из %d" % (sum(load), AMMO_MAX), 30, (322, 120), (240, 214, 90))
        rows = (("Обычные", "бесплатно"), ("Бронебойные", "%d серебра за выстрел, урон и пробитие выше" % price),
                ("Фугасные", "бесплатно, взрыв; пробивают плохо"))
        for n, (name, about) in enumerate(rows):
            y = 156 + n * 92
            pygame.draw.rect(s, (46, 56, 48), (24, y, 596, 80), border_radius=10)
            self.text(s, name, 32, (40, y + 26), anchor="midleft")
            self.text(s, about, 20, (40, y + 58), (190, 200, 180), "midleft")
            self.text(s, str(load[n]), 44, (470, y + 40))
            for x, step, label in ((370, -5, "-5"), (520, 5, "+5")):
                can = load[n] >= 5 if step < 0 else sum(load) + 5 <= AMMO_MAX
                if step < 0 and sum(load) <= 10:
                    can = False  # совсем без снарядов в бой не выехать
                if self.button((x, y + 12, 62, 56), label, 34, enabled=can):
                    load[n] += step
                    save["load"][tid] = load
                    store_save()

    def installed(self, spec):
        """модули на танке: у премиум и коллекционных всё стоит сразу"""
        return top_mods(all_modules(spec)) if spec["cat"] else self.save["mods"].get(spec["id"], [])

    def module_state(self, spec, key):
        save, tid = self.save, spec["id"]
        if key in self.installed(spec):
            return "done"
        if key in save["owned_mods"].get(tid, []):
            return "owned"
        if key in save["res_mods"].get(tid, []):
            return "buy"
        parent = module_parents(spec["tier"])[key]
        if tid in save["garage"] and (not parent or parent in save["res_mods"].get(tid, [])):
            return "research"
        return "locked"

    def module_icon(self, kind, x, y, color):
        s, draw = self.canvas, pygame.draw
        if kind == "gun":
            draw.line(s, color, (x - 22, y + 10), (x + 22, y - 10), 6)
            draw.circle(s, color, (x - 16, y + 7), 10)
        elif kind == "turret":
            draw.ellipse(s, color, (x - 18, y - 12, 32, 24))
            draw.line(s, color, (x + 8, y), (x + 25, y), 5)
        elif kind == "engine":
            draw.rect(s, color, (x - 18, y - 6, 36, 18), border_radius=3)
            for i in range(4):
                s.fill(color, (x - 16 + i * 9, y - 14, 6, 9))
        else:
            draw.rect(s, color, (x - 24, y - 10, 48, 20), 4, border_radius=10)
            for i in range(3):
                draw.circle(s, color, (x - 13 + i * 13, y), 5)

    def module_box(self, spec, key, x, y):
        s = self.canvas
        state = self.module_state(spec, key)
        xp, silver = module_price(spec, key)
        r = pygame.Rect(x, y, 72, 64)
        col = {"done": (64, 104, 70), "owned": (110, 92, 60), "buy": (60, 90, 130), "research": (92, 96, 72), "locked": (50, 52, 48)}[state]
        pygame.draw.rect(s, col, r, border_radius=8)
        chosen = self.sel == ("mod", key)
        pygame.draw.rect(s, (245, 210, 90) if chosen else (150, 156, 130), r, 3 if chosen else 1, border_radius=8)
        self.module_icon(MODULES[key][3], r.centerx, r.centery - 5, (225, 228, 215) if state != "locked" else (128, 130, 120))
        label = {"done": "стоит", "owned": "снят", "buy": "%d сер." % silver, "research": "%d оп." % xp, "locked": "%d оп." % xp}[state]
        self.text(s, label, 18, (r.centerx, r.bottom - 9))
        if any(r.collidepoint(p) for p in self.clicked):
            self.sel = ("mod", key)
            self.clicked = []

    def module_tree(self, spec):
        """цепочки модулей; в конце цепочки висит следующий танк"""
        s, save = self.canvas, self.save
        tid = spec["id"]
        line = lambda a, b, c=(150, 156, 130): pygame.draw.line(s, c, a, b, 3)
        parents = module_parents(spec["tier"])
        gun_chain = ["g1"] + [k for k in ("t1", "g2") if k in parents and parents[k]]
        rows = [gun_chain, [] if "t1" in gun_chain else ["t1"], [k for k in ("e1", "e2") if k in parents], ["r1"]]
        ys = [100, 196, 292, 388]
        if spec["cat"]:
            self.text(s, "Танк уже полностью улучшен", 26, (320, 462), (240, 214, 90))
        if spec["parent"]:
            p = BY_ID[spec["parent"]]
            state, on = self.tank_state(CLASSES[p])
            line((60, 190), (60, 210))
            if self.tank_card((8, 116, 122, 76), p, "< назад", self.sel == ("tank", spec["parent"]), on):
                self.sel = ("tank", spec["parent"])
        state, on = self.tank_state(spec)
        if self.tank_card((8, 210, 132, 92), self.view, state, self.sel == ("tank", tid), on):
            self.sel = ("tank", tid)
        used = [y for y, row in zip(ys, rows) if row]
        line((140, 256), (156, 256))
        line((156, used[0] + 32), (156, used[-1] + 32))
        ends = {}
        for y, row in zip(ys, rows):
            x = 172
            if row:
                line((156, y + 32), (x, y + 32))
            for n, key in enumerate(row):
                if n:
                    line((x - 14, y + 32), (x, y + 32))
                self.module_box(spec, key, x, y)
                ends[key] = (x + 72, y)
                x += 86
        for c in children(tid):
            x, y = ends[c["need"]]
            line((x, y + 32), (x + 14, y + 32), (240, 214, 90))
            state, on = self.tank_state(c)
            if self.tank_card((x + 14, y - 4, 132, 76), BY_ID[c["id"]], state, self.sel == ("tank", c["id"]), on):
                if self.sel == ("tank", c["id"]):  # второе нажатие открывает танк
                    self.open_tank(BY_ID[c["id"]])
                else:
                    self.sel = ("tank", c["id"])
        if is_elite(save, tid) and not spec["cat"]:
            own = save["tank_xp"].get(tid, 0)
            gold = min(save["gold"], own // 25)
            if self.button((430, 196, 200, 64), "В свободный", 26, enabled=gold > 0,
                           sub="%d опыта за %d зол." % (gold * 25, gold)):
                save["gold"] -= gold
                save["tank_xp"][tid] = own - gold * 25
                save["free_xp"] += gold * 25
                store_save()

    # -- панель характеристик
    def stat_rows(self, spec, mods):
        equip = self.save["equip"].get(spec["id"], [])
        st = stats_of(spec, mods, equip, self.save["crew"].get(spec["kind"], {}))
        front, side, rear = armor_mm(spec)
        volley, shells = spec.get("burst", 1), spec.get("drum", 1)
        if spec.get("double"):
            volley = 2
        cycle = st["reload"] + (shells - 1) * spec.get("gap", 0)
        # название, значение, чем больше тем лучше, формат
        return [("Прочность", int(st["hp"]), True, "%d"), ("Урон", int(st["dmg"]), True, "%d"),
                ("Перезарядка, с", st["reload"], False, "%.2f"),
                ("Между выстрелами, с", spec.get("gap"), False, "%.2f"),  # у барабана и двух стволов
                ("После залпа, с", st["reload"] + SALVO_EXTRA if spec.get("double") else None, False, "%.2f"),
                ("Урон в минуту", int(st["dmg"] * volley * shells * 60 / cycle), True, "%d"),
                ("Броня лба, мм", front, True, "%d"), ("Броня борта, мм", side, True, "%d"),
                ("Броня кормы, мм", rear, True, "%d"),
                ("Пробитие, мм", gun_pen(spec), True, "%d"),
                ("Скорость снаряда, м/с", int(shell_speed(spec) * 0.4), True, "%d"),
                ("Скорость, км/ч", st["speed"] * 0.3, True, "%.1f"),
                ("Поворот корпуса, °/с", st["turn"] * 57.3 * 0.3, True, "%.1f"),
                ("Наведение орудия, °/с" if spec["kind"] in ("t", "a") else "Поворот башни, °/с", st["tturn"] * 57.3 * 0.3,
                 True, "%.1f"),
                ("Обзор, м", int(st["view"] * 0.4), True, "%d"),
                ("Маскировка стоя, %", int(st["camo"] * 100), True, "%d"),
                ("Маскировка в ходу, %", int(st["camo_move"] * 100), True, "%d"),
                ("Дальность стрельбы, м", int(spec["range"] * 0.4) if "range" in spec else None, True, "%d"),
                ("Радиус взрыва, м", int(spec["blast"] * 0.4) if "blast" in spec else None, True, "%d")]

    def stat_panel(self, spec):
        """характеристики выбранного модуля или танка и насколько они лучше или хуже"""
        s = self.canvas
        pygame.draw.rect(s, (24, 28, 26), (648, 66, 306, 404), border_radius=10)
        if self.button((868, 70, 82, 30), "Схема", 20, self.scheme):
            self.scheme = not self.scheme
        if self.scheme:
            self.scheme_panel(CLASSES[BY_ID[self.sel[1]]] if self.sel[0] == "tank" else spec)
            return
        current = self.stat_rows(spec, self.installed(spec))
        kind, key = self.sel
        new = None
        if kind == "mod" and key in all_modules(spec):
            title, note = mod_name(key, spec), MODULES[key][1]
            if key == "t1" and spec["kind"] == "t":
                note = "прочность, обзор, наведение орудия"
            have = self.installed(spec)
            if key not in have:
                new = self.stat_rows(spec, [m for m in have if MODULES[m][3] != MODULES[key][3]] + [key])
            else:
                new, current = current, self.stat_rows(spec, [m for m in have if m != key])
                note = "стоит, даёт прирост:"
        elif kind == "tank" and key != spec["id"]:
            other = CLASSES[BY_ID[key]]
            title, note = other["name"], "по сравнению с " + spec["name"]
            new = self.stat_rows(other, self.installed(other))
        else:
            title, note = spec["name"], spec.get("trait") or spec["role"]
            if spec["kind"] == "t":
                note += ", башня не вращается"
        noted = CLASSES[BY_ID[key]] if kind == "tank" else spec
        if noted.get("drum"):
            note += ", барабан: %d" % noted["drum"]
        self.text(s, title, 30, (660, 84), (240, 214, 90), "midleft", maxw=200)
        self.text(s, note, 19, (660, 106), (180, 186, 170), "midleft", maxw=286)
        rows = [(row, new[n][1] if new else row[1]) for n, row in enumerate(current)]
        rows = [(row, shown) for row, shown in rows if row[1] is not None or shown is not None]
        step = min(28, 336 // max(1, len(rows) - 1))
        for n, ((label, value, more_is_better, fmt), shown) in enumerate(rows):
            y = 128 + n * step
            self.text(s, label, 21, (660, y), anchor="midleft", maxw=170)
            self.text(s, "-" if shown is None else fmt % shown, 23, (880, y), anchor="midright")
            diff = 0 if shown is None or value is None else shown - value
            if new and abs(diff) > 0.004:
                good = (diff > 0) == more_is_better
                color = (110, 225, 110) if good else (240, 100, 90)
                tri = [(892, y + 4), (902, y + 4), (897, y - 5)] if diff > 0 else [(892, y - 4), (902, y - 4), (897, y + 5)]
                pygame.draw.polygon(s, color, tri)
                self.text(s, fmt % abs(diff), 20, (948, y), color, "midright")
            s.fill((60, 66, 58), (660, y + step // 2 - 2, 280, 2))

    def scheme_panel(self, spec):
        """вид сверху: где у танка стоят модули и сидит экипаж"""
        s = self.canvas
        self.text(s, spec["name"], 30, (660, 84), (240, 214, 90), "midleft", maxw=200)
        self.text(s, "перед", 18, (801, 112), (180, 186, 170))
        cx, cy, half_w, half_h = 801, 292, 118, 150
        for side in (-1, 1):
            pygame.draw.rect(s, (52, 56, 50), (cx + side * half_w - 14, cy - half_h - 8, 28, half_h * 2 + 16),
                             border_radius=10)
        pygame.draw.rect(s, (70, 82, 62), (cx - half_w + 10, cy - half_h, half_w * 2 - 20, half_h * 2),
                         border_radius=14)
        for key, (u, v) in module_layout(spec).items():
            for side in ((-1, 1) if key == "tracks" else (1,)):
                x, y = int(cx + v * side * half_w), int(cy - u * half_h)
                draw_part(s, key, x, y - 6, (236, 238, 224))
                if key != "tracks" or side > 0:
                    self.text(s, PART_NAMES[key], 17, (min(x, 916), y + 17), (240, 214, 90))
        self.text(s, "Попал по месту — можешь повредить", 18, (801, 458), (180, 186, 170), maxw=290)

    def action_bar(self, spec):
        """большая кнопка действия для выбранного модуля или танка"""
        save = self.save
        kind, key = self.sel
        rect = (650, 478, 302, 56)
        if kind == "mod" and key in all_modules(spec):
            tid, state = spec["id"], self.module_state(spec, key)
            xp, silver = module_price(spec, key)
            if state in ("done", "owned"):
                label = "СНЯТЬ" if state == "done" else "УСТАНОВИТЬ"
                if self.button(rect, label, 32, state == "owned", not spec["cat"],
                               sub="у этого танка стоит всегда" if spec["cat"] else None):
                    fitted = [m for m in save["mods"].get(tid, []) if MODULES[m][3] != MODULES[key][3]]
                    if state != "done":
                        fitted.append(key)
                    save["mods"][tid] = fitted
                    store_save()
                    self.audio.play("fix")
            elif state == "buy":
                if self.button(rect, "КУПИТЬ: %d серебра" % silver, 30, True,
                               tid in save["garage"] and save["silver"] >= silver):
                    save["silver"] -= silver
                    save["mods"][tid] = [m for m in save["mods"].get(tid, [])
                                         if MODULES[m][3] != MODULES[key][3]] + [key]
                    save["owned_mods"].setdefault(tid, []).append(key)
                    store_save()
                    self.audio.play("fix")
            else:
                sub = None
                if tid not in save["garage"]:
                    sub = "сначала купите танк"
                elif state == "locked":
                    sub = "сначала: " + mod_name(module_parents(spec["tier"])[key], spec)
                if self.button(rect, "ИЗУЧИТЬ: %d опыта" % xp, 30, False,
                               state == "research" and self.xp_for(tid) >= xp, sub=sub):
                    if self.spend_xp(tid, xp):
                        save["res_mods"].setdefault(tid, []).append(key)
                        store_save()
                        self.audio.play("fix")
            return
        c = CLASSES[BY_ID[key]]
        tid = c["id"]
        if c is not spec and self.tab == 0:
            if self.button((500, 412, 140, 56), "Открыть >", 28):
                self.open_tank(BY_ID[tid])
                return
        if tid in save["garage"]:
            price = self.sell_price(tid)
            if price:
                rect = (650, 478, 196, 56)
            if self.button(rect, "Выбран" if save["tank_id"] == tid else "Выбрать для боя", 26 if price else 32, True):
                save["tank_id"] = tid
                store_save()
            if price:
                ask = self.selling == tid
                if self.button((850, 478, 102, 56), "Точно?" if ask else "Продать", 24, ask,
                               sub=("+%d зол." if c["cat"] else "+%d сер.") % price if ask else None):
                    if ask:
                        self.sell_tank(tid)
                    else:
                        self.selling = tid
        elif c["cat"]:
            price = (PREMIUM_GOLD if c["cat"] == "premium" else COLLECTOR_GOLD)[c["tier"]]
            if self.button(rect, "КУПИТЬ: %d золота" % price, 30, True, save["gold"] >= price):
                save["gold"] -= price
                self.add_tank(tid)
        elif tid in save["researched"]:
            price = TIER_PRICE[c["tier"]]
            if self.button(rect, "КУПИТЬ: %d серебра" % price, 30, True, save["silver"] >= price):
                save["silver"] -= price
                self.add_tank(tid)
        else:
            parent = CLASSES[BY_ID[c["parent"]]]
            pid, cost = parent["id"], TIER_XP[c["tier"]]
            ready = pid in save["garage"] and c["need"] in save["res_mods"].get(pid, [])
            sub = None
            if pid not in save["garage"]:
                sub = "сначала купите " + parent["name"]
            elif not ready:
                sub = "сначала: %s на %s" % (mod_name(c["need"], parent), parent["name"])
            if self.button(rect, "ИЗУЧИТЬ: %d опыта" % cost, 30, False, ready and self.xp_for(pid) >= cost, sub=sub):
                if self.spend_xp(pid, cost):
                    save["researched"].append(tid)
                    store_save()
                    self.audio.play("fix")

    def sell_price(self, tid):
        """сколько дадут за танк (золотом за премиум и коллекционный, иначе серебром); 0 — продать нельзя"""
        starters = {line[0][0][0] for line in LINES}
        if tid in starters or self.locked_tank(tid):
            return 0
        c = CLASSES[BY_ID[tid]]
        if c["cat"]:  # 75% полной цены
            return (PREMIUM_GOLD if c["cat"] == "premium" else COLLECTOR_GOLD)[c["tier"]] * 3 // 4
        return TIER_PRICE[c["tier"]] // 2

    def sell_tank(self, tid):
        save, price = self.save, self.sell_price(tid)
        self.selling = None
        if not price or tid not in save["garage"]:
            return
        save["garage"].remove(tid)
        save["gold" if CLASSES[BY_ID[tid]]["cat"] else "silver"] += price
        if save["tank_id"] == tid:
            save["tank_id"] = "ms1"
        store_save()
        self.audio.play("fix")

    def add_tank(self, tid):
        save = self.save
        save["garage"].append(tid)
        if tid not in save["researched"]:
            save["researched"].append(tid)
        save["tank_id"] = tid
        store_save()
        self.audio.play("win")

    # -- магазин и сундуки
    def goods_list(self, cat):
        """товары раздела: (ключ, название, описание, цены [(валюта, сколько)], выдача, уже есть, картинка)"""
        save, out = self.save, []

        def add(key, title, note, prices, give, owned=False, art=None):
            out.append((key, title, note, prices, give, owned, art))

        def gold_or(gold, money="silver"):
            return [("gold", gold), (money, in_silver(gold) if money == "silver" else in_tokens(gold))]

        def plus(field, n):
            return lambda: save.update({field: save.get(field, 0) + n})

        if cat == "supply":
            stock = save["stock"]
            for key, gear in GEAR.items():
                price = gear[2] * SUPPLY_PACK * 4 // 5
                add("g" + key, "%s ×%d" % (gear[0], SUPPLY_PACK), "в запасе: %d" % stock.get(key, 0),
                    [("silver", price), ("tokens", max(4, price // 200))],
                    lambda key=key: stock.update({key: stock.get(key, 0) + SUPPLY_PACK}))
        elif cat == "boost":
            for field, title, packs in BOOSTERS:
                for n, price in packs:
                    add("%s%d" % (field, n), "%s ×%d" % (title, n), "боёв в запасе: %d" % save.get(field, 0),
                        gold_or(price, "tokens"), plus(field, n))
        elif cat == "chests":
            for rank, title, note, packs in (
                    (0, "Сундук", "серебро и шанс на танк", ((1, 100), (5, 450), (10, 850))),
                    (1, "Большой сундук", "больше наград и золото", ((1, 400), (3, 1140), (5, 1800)))):
                for n, price in packs:
                    add("chest%d_%d" % (rank, n), "%s ×%d" % (title, n), note, gold_or(price, "tokens"),
                        lambda rank=rank, n=n: open_many(save, rank, n))
            for kind, title, note, price, money, owned in (
                    ("silver", "Серебряный сундук", "от 15000 до 60000 серебра", 90, "tokens", False),
                    ("xp", "Сундук опыта", "от 1500 до 6000 свободного опыта", 60, "silver", False),
                    ("look", "Гардеробный сундук", "новая аватарка, фон или окраска", 25, "silver",
                     not locked_looks(save)),
                    ("supply", "Сундук припасов", "15 случайных предметов снаряжения", 30, "silver", False),
                    ("tank", "Танковый сундук", "танк с шансом 35%, иначе 150000 серебра", 700, "tokens", False)):
                add(kind, title, note, gold_or(price, money), lambda kind=kind: themed_chest(save, kind),
                    owned=owned)
        elif cat == "silver":
            for n, price in SILVER_PACKS:
                add("s%d" % n, "%d серебра" % n, "%d серебра за 1 золото" % (n // price), gold_or(price, "tokens"),
                    plus("silver", n))
        elif cat == "xp":
            tid = save["tank_id"]
            for n, price in TANK_PACKS:
                add("t%d" % n, "+%d опыта танку" % n, "только на: %s" % CLASSES[BY_ID[tid]]["name"],
                    gold_or(price), lambda n=n: save["tank_xp"].update({tid: save["tank_xp"].get(tid, 0) + n}))
            for n, price in FREE_PACKS:
                add("f%d" % n, "+%d свободного опыта" % n, "на любой танк", gold_or(price), plus("free_xp", n))
        elif cat == "camo":
            cls = BY_ID[save["tank_id"]]
            for n in range(1, len(CAMOS)):
                price = CAMOS[n][1]
                add("c%d" % n, CAMOS[n][0], "для всех танков",
                    [("silver", price), ("tokens", max(4, price // 100))],
                    lambda n=n: save["camos"].__setitem__(n, True), owned=save["camos"][n],
                    art=lambda n=n: self.thumb(cls, camo_color(n), 0, 72, 46))
        else:
            avatars = cat == "avatars"
            names, free = (AVATARS, FREE_AVATARS) if avatars else (BACKDROPS, FREE_BGS)
            for n, item in enumerate(names):
                if n not in free:
                    add("%s%d" % (cat, n), item[0], "аватарка профиля" if avatars else "фон профиля",
                        gold_or(20 if avatars else 30), lambda n=n: save[cat].append(n),
                        owned=has_look(save, cat, n),
                        art=lambda n=n: self.picture(cat, n, 46 if avatars else 76))
        return out

    def buy_goods(self, item, money):
        key, title, note, prices, give, owned, art = item
        save, price = self.save, dict(prices)[money]
        if owned or save[money] < price:
            return
        save[money] -= price
        got = give()
        if got:
            self.loot = got
        else:
            self.bought = title
        store_save()
        self.audio.play("fix")

    def scroll_shop(self, dy):
        self.shop_scroll = clamp(self.shop_scroll + dy, 0, self.shop_max)

    def goods(self):
        """все товары одним списком, который листается пальцем"""
        s = self.canvas
        if not self.fingers and abs(self.shop_speed) > 0.5:  # после броска список докатывается
            self.scroll_shop(self.shop_speed)
            self.shop_speed *= 0.92
        self.clicked = [p for p in self.clicked if SHOP_AREA.collidepoint(p)]  # срезанное не нажимается
        s.set_clip(SHOP_AREA)
        y = SHOP_AREA.y + 4 - int(self.shop_scroll)
        for cat, name in SHOP_CATS:
            items = self.goods_list(cat)
            if -36 < y - SHOP_AREA.y and y < H:
                self.text(s, name, 32, (16, y + 17), (240, 214, 90), "midleft")
                s.fill((110, 118, 90), (16, y + 33, W - 44, 2))
            y += 40
            for n, item in enumerate(items):
                r = pygame.Rect(8 + n % 3 * 313, y + n // 3 * 118, 305, 112)
                if r.bottom <= SHOP_AREA.y or r.y >= H:
                    continue
                self.goods_card(r, item)
            y += (len(items) + 2) // 3 * 118 + 6
        s.set_clip(None)
        view = SHOP_AREA.h
        total = y + int(self.shop_scroll) - SHOP_AREA.y
        self.shop_max = max(0, total - view)
        size = max(30, view * view // total)
        top = SHOP_AREA.y + (view - size) * min(1.0, self.shop_scroll / max(1, self.shop_max))
        s.fill((170, 176, 140), (W - 9, int(top), 6, size))
        if self.bought:
            r = pygame.Rect(180, H - 40, 600, 34)
            pygame.draw.rect(s, (28, 60, 34), r, border_radius=10)
            self.text(s, "Куплено: %s" % self.bought, 23, r.center, (150, 220, 150), maxw=580)

    def goods_card(self, r, item):
        s = self.canvas
        key, title, note, prices, give, owned, art = item
        pygame.draw.rect(s, (48, 58, 46), r, border_radius=10)
        x = r.x + 10
        if art:
            img = art()
            s.blit(img, img.get_rect(center=(r.x + 46, r.y + 49)))
            x = r.x + 90
        self.text(s, title, 23, (r.x + 10, r.y + 16), (240, 214, 90), "midleft", maxw=r.w - 20)
        self.text(s, note, 18, (x, r.y + 42), (205, 210, 195), "midleft", maxw=r.right - x - 8)
        if owned:
            self.text(s, "есть", 26, (r.centerx if not art else r.centerx + 40, r.y + 86), (150, 220, 150))
            return
        for n, (money, price) in enumerate(prices):
            b = pygame.Rect(r.x + 7 + n * 148, r.y + 66, 143, 40)
            sure = self.confirm == (key, money)
            able = self.save[money] >= price
            pygame.draw.rect(s, (190, 146, 52) if sure else MONEY_COLORS[money] if able else (54, 56, 52), b,
                             border_radius=9)
            pygame.draw.rect(s, (200, 204, 180), b, 2, border_radius=9)
            self.text(s, "Точно?" if sure else MONEY_NAMES[money] % price, 23, b.center,
                      (255, 255, 255) if able else (140, 142, 134), maxw=b.w - 8)
            if able and any(b.collidepoint(p) for p in self.clicked):
                self.clicked = []
                if sure:  # покупка только вторым нажатием, чтобы не потратить случайно
                    self.confirm = None
                    self.buy_goods(item, money)
                else:
                    self.confirm, self.bought = (key, money), None

    def shop(self):
        s = self.canvas
        if self.loot:
            self.show_loot()
            return
        self.header("МАГАЗИН")
        for n, name in enumerate(("Премиум", "Коллекционные", "Товары")):
            if self.button((200 + n * 190, 68, 180, 44), name, 27, self.shop_tab == n):
                self.shop_tab = n
                self.shop_speed, self.confirm, self.bought = 0.0, None, None
        if self.shop_tab == 2:
            self.goods()
            return
        cat = ("premium", "collector")[self.shop_tab]
        special = sorted((i for i, c in enumerate(CLASSES) if c["cat"] == cat), key=lambda i: CLASSES[i]["tier"])
        for n, i in enumerate(special):
            state, on = self.tank_state(CLASSES[i])
            if self.tank_card((12 + n % 5 * 188, 118 + n // 5 * 62, 184, 59), i, state):
                self.open_tank(i)
        self.text(s, "Покупаются за золото, выпадают из сундуков. Свободка и серебро x%s" % CAT_BONUS[cat],
                  23, (W / 2, 505))

    # -- задания и батл пасс
    def ready_chests(self, q):
        """сундуки, которые уже можно открыть: (вид, очки)"""
        points = len(quests_done(q, QUESTS)) * QUEST_POINTS
        return [("day", n) for n in DAY_CHESTS if points >= n and n not in q["day_taken"]] + \
            [("week", n) for n in WEEK_CHESTS if q["points"] >= n and n not in q["week_taken"]]

    def show_loot(self):
        """окно с содержимым сундука; пока открыто, остальной экран не нажимается"""
        s = self.canvas
        s.fill((34, 40, 34))
        pygame.draw.rect(s, (60, 50, 30), (180, 60, 600, 420), border_radius=14)
        self.text(s, "ВАША НАГРАДА", 46, (W / 2, 100), (240, 214, 90))
        for n, line in enumerate(self.loot[:8]):
            self.text(s, line, 30, (W / 2, 148 + n * 34))
        if len(self.loot) > 8:
            self.text(s, "и ещё %d" % (len(self.loot) - 8), 24, (W / 2, 420))
        if self.button((W / 2 - 110, 434, 220, 40), "Забрать", 32, active=True):
            self.loot = None

    def chest_button(self, rect, label, taken, ready):
        sub = "получен" if taken else "ОТКРЫТЬ" if ready else "закрыт"
        return self.button(rect, label, 28, ready and not taken, ready and not taken, sub=sub)

    def quest_row(self, rect, quest, q, reward):
        key, goal, title = quest
        s, r = self.canvas, pygame.Rect(rect)
        have = min(goal, q["c"].get(key, 0))
        done = have >= goal
        pygame.draw.rect(s, (56, 92, 60) if done else (46, 56, 48), r, border_radius=8)
        self.text(s, title, 24, (r.x + 10, r.y + 17), anchor="midleft")
        self.text(s, "готово" if done else reward, 20, (r.right - 10, r.y + 17),
                  (150, 230, 150) if done else (240, 214, 90), "midright")
        s.fill((24, 28, 26), (r.x + 10, r.bottom - 14, r.w - 110, 6))
        s.fill((140, 200, 110), (r.x + 10, r.bottom - 14, int((r.w - 110) * have / goal), 6))
        self.text(s, "%d / %d" % (have, goal), 19, (r.right - 10, r.bottom - 11), anchor="midright")

    def quests_menu(self):
        s, save = self.canvas, self.save
        if self.loot:
            self.show_loot()
            return
        q = refresh_quests(save)
        self.header("ЗАДАНИЯ")
        points = len(quests_done(q, QUESTS)) * QUEST_POINTS
        top = len(QUESTS) * QUEST_POINTS
        self.text(s, "Сегодня: %d очков" % points, 26, (30, 84), (240, 214, 90), "midleft")
        s.fill((24, 28, 26), (30, 102, 650, 12))
        s.fill((240, 214, 90), (30, 102, int(650 * points / top), 12))
        for need in DAY_CHESTS:
            x = 30 + 650 * need // top
            s.fill((255, 255, 255), (x, 98, 2, 20))
            if self.chest_button((x - 44, 122, 88, 56), str(need), need in q["day_taken"], points >= need):
                q["day_taken"].append(need)
                self.loot = open_chest(save)
                store_save()
                self.audio.play("win")
        for n, quest in enumerate(QUESTS):
            self.quest_row((8 + n % 2 * 362, 190 + n // 2 * 62, 356, 54), quest, q, "+%d очков" % QUEST_POINTS)
        pygame.draw.rect(s, (52, 46, 30), (736, 80, 216, 422), border_radius=12)
        self.text(s, "НЕДЕЛЬНАЯ", 30, (844, 102), (240, 214, 90))
        self.text(s, "НАГРАДА", 30, (844, 126), (240, 214, 90))
        self.text(s, "Очки за неделю: %d" % q["points"], 23, (844, 158))
        for rank, need in enumerate(WEEK_CHESTS, 1):
            y = 180 + (rank - 1) * 116
            s.fill((24, 28, 26), (752, y + 78, 184, 8))
            s.fill((240, 214, 90), (752, y + 78, int(184 * min(1, q["points"] / need)), 8))
            if self.chest_button((752, y, 184, 70), "%d очков" % need, need in q["week_taken"], q["points"] >= need):
                q["week_taken"].append(need)
                self.loot = open_chest(save, rank)
                store_save()
                self.audio.play("win")
        now = datetime.datetime.now()
        left = 1440 - now.hour * 60 - now.minute
        self.text(s, "Дневные обновятся через", 20, (844, 414))
        self.text(s, "%d ч %02d мин" % (left // 60, left % 60), 22, (844, 434), (240, 214, 90))
        self.text(s, "Недельные: в понедельник", 20, (844, 458))
        self.text(s, "в 00:00 (ещё дней: %d)" % (7 - now.weekday()), 20, (844, 478))
        if save["chests"] and self.button((8, 502, 320, 34), "Старые сундуки: %d, открыть" % save["chests"], 24, True):
            save["chests"] -= 1
            self.loot = open_chest(save)
            store_save()

    def pass_menu(self):
        s, save = self.canvas, self.save
        if self.loot:
            self.show_loot()
            return
        q = refresh_quests(save)
        self.header("БАТЛ ПАСС")
        now = datetime.date.today()
        next_month = datetime.date(now.year + now.month // 12, now.month % 12 + 1, 1)
        level = q["level"]
        self.text(s, "Уровень %d из %d.  До нового сезона дней: %d" % (level, PASS_LEVELS, (next_month - now).days),
                  26, (30, 76), (240, 214, 90), "midleft")
        s.fill((24, 28, 26), (30, 92, 900, 10))
        s.fill((140, 190, 250), (30, 92, 900 * level // PASS_LEVELS, 10))
        self.text(s, "Задания пасса на сегодня (каждое даёт уровень):", 23, (30, 118), anchor="midleft")
        for n, quest in enumerate(pass_today()):
            self.quest_row((8 + n * 317, 132, 310, 58), quest, q, "+1 ур.")
        if self.pass_page is None:
            self.pass_page = min((PASS_LEVELS - 1) // 12, level // 12)
        for n in range(12):
            lvl = self.pass_page * 12 + n + 1
            r = pygame.Rect(8 + n % 6 * 158, 204 + n // 6 * 122, 152, 114)
            kind, value, label = pass_reward(lvl, q["month"])
            taken, open_ = lvl in q["pass_taken"], lvl <= level
            col = (56, 70, 60) if taken else (60, 96, 150) if open_ else (46, 50, 46)
            if kind == "tank":
                col = (204, 162, 28) if lvl == 30 else (36, 92, 190)
            pygame.draw.rect(s, col, r, border_radius=10)
            pygame.draw.rect(s, (245, 210, 90) if open_ and not taken else (130, 140, 120), r, 2, border_radius=10)
            self.text(s, str(lvl), 30, (r.centerx, r.y + 18), (240, 214, 90) if kind != "tank" else (255, 255, 255))
            self.text(s, label, 21, (r.centerx, r.y + 50))
            if open_ and not taken:
                if self.button((r.x + 16, r.y + 72, 120, 34), "Забрать", 24, True):
                    self.loot = claim_pass(save, lvl)
                    store_save()
                    self.audio.play("win")
            else:
                self.text(s, "получено" if taken else "закрыто", 20, (r.centerx, r.y + 90), (180, 188, 170))
        pages = (PASS_LEVELS + 11) // 12
        if self.button((8, 456, 150, 64), "< Назад", 30, enabled=self.pass_page > 0):
            self.pass_page -= 1
        if self.button((802, 456, 150, 64), "Дальше >", 30, enabled=self.pass_page < pages - 1):
            self.pass_page += 1
        self.text(s, "Страница %d из %d" % (self.pass_page + 1, pages), 24, (250, 488))
        waiting = [n for n in range(1, level + 1) if n not in q["pass_taken"]]
        if self.button((340, 456, 280, 64), "Забрать всё: %d" % len(waiting), 32, bool(waiting), bool(waiting)):
            items = []
            for n in waiting:
                items += claim_pass(save, n)
            self.loot = sorted(items, key=lambda x: not x.startswith("ТАНК"))
            store_save()
            self.audio.play("win")

    def tab_equip(self, spec, have):
        s, save, tid = self.canvas, self.save, spec["id"]
        installed = save["equip"].setdefault(tid, [])
        owned = save["equip_owned"].setdefault(tid, [])
        price = 800 * spec["tier"]
        for n, (title, min_tier, options) in enumerate(EQUIP):
            y = 134 + n * 112
            locked = spec["tier"] < min_tier
            self.text(s, title + (" (с уровня %s)" % ROMAN[min_tier] if locked else ""), 28, (322, y),
                      (240, 214, 90))
            for m, (key, name, desc) in enumerate(options):
                status = "стоит" if key in installed else "поставить" if key in owned else "%d серебра" % price
                can = have and not locked and (key in owned or save["silver"] >= price)
                if self.button((96 + m * 228, y + 16, 222, 70), name, 28, key in installed, can,
                               sub="%s, %s" % (desc, status)):
                    if key not in owned:
                        save["silver"] -= price
                        owned.append(key)
                    for other, _, _ in options:
                        if other in installed:
                            installed.remove(other)
                    installed.append(key)
                    store_save()
                    self.audio.play("fix")

    def tab_crew(self, spec, have):
        s, save = self.canvas, self.save
        crew = save["crew"].setdefault(spec["kind"], {})
        group = {"l": "все лёгкие танки", "m": "все средние танки", "h": "все тяжёлые танки", "t": "все ПТ-САУ", "a": "вся артиллерия"}[spec["kind"]]
        self.text(s, "Экипаж: " + group, 28, (322, 142), (240, 214, 90))
        for n, (key, name, desc) in enumerate(CREW):
            lvl = crew.get(key, 0)
            price = 1500 * (lvl + 1) ** 2
            sub = "максимум" if lvl >= CREW_MAX else "%s за уровень, %d серебра" % (desc, price)
            if self.button((96, 162 + n * 78, 450, 70), "%s  %d/%d" % (name, lvl, CREW_MAX), 30,
                           enabled=lvl < CREW_MAX and save["silver"] >= price, sub=sub):
                save["silver"] -= price
                crew[key] = lvl + 1
                store_save()
                self.audio.play("fix")

    def tab_camo(self, spec, have):
        s, save = self.canvas, self.save
        cls = BY_ID[spec["id"]]
        for n, (name, price, color) in enumerate(CAMOS):
            r = pygame.Rect(12 + n % 4 * 158, 96 + n // 4 * 93, 152, 88)
            owned = save["camos"][n]
            price *= 4
            can = owned or save["silver"] >= price
            chosen = save["camo"] == n
            pygame.draw.rect(s, (96, 82, 46) if chosen else (60, 76, 58) if can else (48, 52, 46), r, border_radius=10)
            pygame.draw.rect(s, (255, 222, 70) if chosen else (130, 140, 116), r, 3 if chosen else 1, border_radius=10)
            art = self.thumb(cls, camo_color(n) if n else NATIONS[spec["nation"]][1], 0, 120, 46)
            s.blit(art, art.get_rect(center=(r.centerx, r.y + 27)))
            self.text(s, name, 20, (r.centerx, r.y + 60), maxw=146)
            self.text(s, "выбрано" if chosen else "есть" if owned else "%d серебра" % price, 18,
                      (r.centerx, r.y + 77), (240, 214, 90) if chosen else (200, 206, 186))
            if can and any(r.collidepoint(q) for q in self.clicked):
                self.clicked = []
                if not owned:
                    save["silver"] -= price
                    save["camos"][n] = True
                save["camo"] = n
                store_save()

    # -- аккаунт
    def enter_account(self):
        self.save = self.accounts.save()
        self.audio.sound_on, self.audio.music_on = self.save["sound"], self.save["music"]
        self.view = BY_ID[self.save["tank_id"]]
        self.nation = CLASSES[self.view]["nation"]
        self.note = ""
        self.form = None
        self.go("menu")

    def open_form(self, title, fields, action, back):
        """fields: список пар (подпись, скрывать ли символы)"""
        self.form = dict(title=title, fields=fields, values=[""] * len(fields), active=0, action=action,
                         back=back, error="", rus=TR.lang in ("ru", "uk"), caps=False)
        self.go("form")

    def type_char(self, ch):
        f = self.form
        if ch.isprintable() and len(f["values"][f["active"]]) < (20 if f["fields"][f["active"]][1] else 14):
            f["values"][f["active"]] += ch

    def erase(self):
        f = self.form
        f["values"][f["active"]] = f["values"][f["active"]][:-1]

    def submit(self):
        f = self.form
        if f["active"] < len(f["fields"]) - 1:
            f["active"] += 1
        else:
            if self.accounts.cloud.on:  # сеть может отвечать несколько секунд
                f["error"] = "Подождите..."
                self.draw_form()
                self.present()
            f["error"] = f["action"](*f["values"]) or ""

    def draw_form(self):
        s, f = self.canvas, self.form
        s.fill((34, 40, 34))
        self.text(s, f["title"], 44, (W / 2, 28), (240, 214, 90))
        for n, (label, secret) in enumerate(f["fields"]):
            y = 54 + n * 52
            self.text(s, label, 28, (300, y + 23), anchor="midright")
            value = f["values"][n]
            shown = "*" * len(value) if secret else value
            if self.button((316, y, 420, 46), shown + ("_" if f["active"] == n else ""), 32, f["active"] == n, raw=True):
                f["active"] = n
        self.text(s, f["error"], 26, (W / 2, 222), (240, 130, 100), maxw=920)
        cyrillic = ["1234567890", "йцукенгшщзхї", "фівапролджєґ", "ячсмитьбю_-"] if TR.lang == "uk" else \
            ["1234567890", "йцукенгшщзхъ", "фывапролджэё", "ячсмитьбю_-"]
        rows = cyrillic if f["rus"] else ["1234567890", "qwertyuiop", "asdfghjkl", "zxcvbnm_-"]
        for r, row in enumerate(rows):
            left = (W - len(row) * 76) // 2
            for c, ch in enumerate(row):
                ch = ch.upper() if f["caps"] else ch
                if self.button((left + c * 76, 240 + r * 58, 72, 52), ch, 34, raw=True):
                    self.type_char(ch)
        bottom = [(("УКР" if TR.lang == "uk" else "РУС") if f["rus"] else "ENG", 110), ("Аа", 80), ("Стереть", 150),
                  ("Отмена", 150), ("Далее" if f["active"] < len(f["fields"]) - 1 else "Готово", 220)]
        x = 98
        for n, (label, width) in enumerate(bottom):
            if self.button((x, 476, width, 54), label, 32, active=n == 4, raw=n == 0):
                if n == 0:
                    f["rus"] = not f["rus"]
                elif n == 1:
                    f["caps"] = not f["caps"]
                elif n == 2:
                    self.erase()
                elif n == 3:
                    self.go(f["back"])
                else:
                    self.submit()
                break
            x += width + 12

    def do_register(self, name, password, repeat):
        error = self.accounts.register(name, password, repeat)
        if not error:
            self.enter_account()
        return error

    def do_login(self, name, password):
        error = self.accounts.login(name, password)
        if not error:
            self.enter_account()
        return error

    def login_form(self, name):
        def action(password):
            error = self.accounts.login(name, password)
            if not error:
                self.enter_account()
            return error
        self.open_form("Вход: " + name, [("Пароль", True)], action, "login")

    def login(self):
        s = self.canvas
        s.fill((34, 40, 34))
        self.text(s, "СТАЛЬНОЙ ОВРАГ", 72, (W / 2, 52), (240, 214, 90))
        names = self.accounts.names()
        self.text(s, "Войдите, чтобы играть", 30, (W / 2, 108))
        pages = max(1, (len(names) + 3) // 4)
        self.page %= pages
        for n, name in enumerate(names[self.page * 4:self.page * 4 + 4]):
            if self.button((60, 140 + n * 72, 400, 62), name, 36, raw=True):
                self.login_form(name)
        if pages > 1 and self.button((160, 436, 200, 46), "Ещё", 30):
            self.page += 1
        if self.button((520, 140, 380, 72), "Войти", 40, active=True, sub="по имени и паролю"):
            self.open_form("Вход", [("Имя", False), ("Пароль", True)], self.do_login, "login")
        if self.button((520, 222, 380, 72), "Новый аккаунт", 36):
            self.open_form("Регистрация", [("Имя", False), ("Пароль", True), ("Ещё раз", True)],
                           self.do_register, "login")
        for n, filename in enumerate(self.accounts.import_files()[:2]):
            if self.button((520, 306 + n * 66, 380, 58), "Загрузить из файла", 28, sub=filename):
                name = self.accounts.import_file(filename)
                self.note = "Аккаунт %s добавлен, войдите с паролем" % name if name else "Файл повреждён"
        if self.accounts.cloud.on:
            self.text(s, "Аккаунт сохраняется в интернете. Не берите пароль от почты или соцсетей.", 22,
                      (W / 2, 470), (180, 190, 170), maxw=900)
        self.text(s, self.note, 26, (W / 2, 500), (150, 220, 150))
        if self.button((14, 12, 140, 48), "Выход", 30):
            self.running = False
        if self.button((786, 12, 160, 48), dict(LANGS)[TR.lang], 30, raw=True):
            self.open_lang()

    def picture(self, kind, index, size=0):
        """готовые аватарки и фоны рисуются один раз"""
        key = (kind, index, size)
        img = self.pictures.get(key)
        if img is None:
            img = draw_avatar(size, index).convert_alpha() if kind == "avatars" else draw_backdrop(index)
            if kind == "bgs" and size:
                img = pygame.transform.smoothscale(img, (size, size * H // W))
            self.pictures[key] = img
        return img

    def profile(self):
        s, save = self.canvas, self.save
        back = self.pictures.get(("profile", save["bg"]))
        if back is None:
            back = self.pictures["profile", save["bg"]] = self.picture("bgs", save["bg"]).copy().convert()
            back.blit(self.profile_veil, (0, 0))
        s.blit(back, (0, 0))
        self.profile_tabs()
        if self.state != "profile":
            return
        if self.ptab == "tanks":
            self.profile_tanks()
            return
        if self.ptab == "replays":
            self.profile_replays()
            return
        s.blit(self.picture("avatars", save["avatar"], 140), (44, 76))
        level = int(math.sqrt(save["xp"] / 500)) + 1
        acc = self.accounts.data["accounts"][self.accounts.current]
        self.text(s, self.accounts.current, 62, (206, 112), anchor="midleft", raw=True)
        self.text(s, "Уровень %d.  В игре с %s" % (level, acc["created"]), 26, (208, 156), (200, 210, 220), "midleft")
        if self.button((206, 178, 190, 46), "Сменить аватарку", 26):
            self.pick = "avatars"
            self.go("looks")
        if self.button((404, 178, 170, 46), "Сменить фон", 26):
            self.pick = "bgs"
            self.go("looks")
        if self.button((720, 80, 200, 50), "Аккаунт", 30, sub="пароль, перенос"):
            self.note = ""
            self.go("account")
        st = save["st"]
        n = max(1, st.get("battles", 0))
        marked = sum(1 for v in save["marks"].values() if v)
        cells = [("Бои", str(save["battles"])), ("Победы", "%.2f%%" % (100 * save["wins"] / max(1, save["battles"]))),
                 ("Средний урон", "%d" % (st.get("damage", 0) / n)), ("Лучший урон", str(save["best_dmg"])),
                 ("Средний опыт", "%d" % (st.get("xp", 0) / n)),
                 ("Точность", "%.2f%%" % (100 * st.get("hits", 0) / max(1, st.get("shots", 0)))),
                 ("Уничтожено за бой", str(save["best_kills"])), ("Танки с отметками", "%d / %d" % (marked, len(CLASSES)))]
        for i, (label, value) in enumerate(cells):
            x, y = 130 + i % 4 * 233, 272 + i // 4 * 96
            s.blit(self.cell_back, (x - 110, y - 26))
            self.text(s, label, 23, (x, y - 6), (185, 195, 205))
            self.text(s, value, 46, (x, y + 34), (150, 235, 130) if label == "Победы" else (255, 255, 255))
        self.text(s, "Урон, опыт, точность и рекорды считаются только в обычных боях: Захват, Командный, Каждый за себя",
                  20, (W / 2, 470), (215, 220, 225))
        self.text(s, "Танков в ангаре: %d из %d.  Всего уничтожено: %d" % (len(save["garage"]), len(CLASSES), save["kills"]),
                  22, (W / 2, 500), (215, 220, 225))

    def pager(self, y, pages):
        """листание страниц"""
        self.page = max(0, min(self.page, pages - 1))
        if pages < 2:
            return
        if self.button((330, y, 90, 38), "<", 34, enabled=self.page > 0):
            self.page -= 1
        self.text(self.canvas, "%d / %d" % (self.page + 1, pages), 28, (W / 2, y + 19))
        if self.button((540, y, 90, 38), ">", 34, enabled=self.page < pages - 1):
            self.page += 1

    def looks(self):
        """выбор аватарки или фона"""
        s, save, kind = self.canvas, self.save, self.pick
        s.fill((34, 40, 34))
        avatars = kind == "avatars"
        if self.button((14, 12, 140, 48), "< Назад", 30):
            self.page = 0
            self.go("profile")
            return
        self.text(s, "АВАТАРКИ" if avatars else "ФОНЫ ПРОФИЛЯ", 48, (W / 2, 36), (240, 214, 90))
        names = AVATARS if avatars else BACKDROPS
        per = 16 if avatars else 10
        first = self.page * per
        for n, item in list(enumerate(names))[first:first + per]:
            i = n - first
            if avatars:
                r = pygame.Rect(28 + i % 8 * 114, 90 + i // 8 * 170, 106, 150)
            else:
                r = pygame.Rect(20 + i % 5 * 186, 96 + i // 5 * 172, 178, 150)
            owned = has_look(save, kind, n)
            current = save["avatar" if avatars else "bg"] == n
            pygame.draw.rect(s, (60, 76, 58), r, border_radius=10)
            img = self.picture(kind, n, 96 if avatars else 166)
            s.blit(img, (r.centerx - img.get_width() // 2, r.y + 6))
            if not owned:
                s.blit(self.disc(22, (10, 10, 10), 170), (r.right - 46, r.y + 4))
                pygame.draw.rect(s, (240, 214, 90), (r.right - 32, r.y + 24, 18, 14), border_radius=3)
                pygame.draw.circle(s, (240, 214, 90), (r.right - 23, r.y + 24), 7, 3)
            self.text(s, item[0], 21, (r.centerx, r.bottom - 32), maxw=r.w - 6)
            self.text(s, "выбрано" if current else "нажмите" if owned else "из сундука", 19,
                      (r.centerx, r.bottom - 13), (240, 214, 90) if current else (180, 190, 170))
            pygame.draw.rect(s, (255, 222, 70) if current else (120, 130, 110), r, 3 if current else 1, border_radius=10)
            if owned and any(r.collidepoint(q) for q in self.clicked):
                save["avatar" if avatars else "bg"] = n
                self.clicked = []
                store_save()
                self.audio.play("fix")
        self.pager(440, (len(names) + per - 1) // per)
        self.text(s, "Новые выпадают из сундуков за задания и батл пасс", 24, (W / 2, 505), (180, 190, 170))

    # -- профиль: танки и реплеи
    def profile_tabs(self):
        if self.button((14, 12, 140, 48), "< Назад", 30):
            self.back()
            return
        for n, (key, name) in enumerate((("main", "Профиль"), ("tanks", "Танки"), ("replays", "Реплеи"))):
            if self.button((230 + n * 172, 12, 164, 48), name, 30, self.ptab == key):
                self.ptab, self.page = key, 0

    def profile_tanks(self):
        s, save = self.canvas, self.save
        for n, (key, name) in enumerate((("tier", "По уровню"), ("kind", "По типу"))):
            if self.button((300 + n * 184, 68, 176, 38), name, 24, self.tsort == key):
                self.tsort, self.page = key, 0
        kinds = ("ЛТ", "КТ", "СТ", "ТТ", "ПТ", "Арта")

        def order(tid):
            c = CLASSES[BY_ID[tid]]
            tier, kind = -c["tier"], kinds.index(c["short"])
            return (tier, kind, c["name"]) if self.tsort == "tier" else (kind, tier, c["name"])
        tanks = sorted(save["garage"], key=order)
        columns = ((150, "Танк"), (400, "Уровень"), (490, "Тип"), (580, "Бои"), (680, "Победы"), (780, "Убийства"),
                   (880, "Смерти"))
        s.blit(self.table_back, (20, 112))
        for x, name in columns:
            self.text(s, name, 22, (x, 128), (240, 214, 90), "midleft" if x == 150 else "center")
        per = 6
        self.pager(496, (len(tanks) + per - 1) // per)
        for i, tid in enumerate(tanks[self.page * per:self.page * per + per]):
            c, y = CLASSES[BY_ID[tid]], 172 + i * 54
            s.fill((74, 82, 70), (30, y - 27, 900, 1))
            art = self.thumb(BY_ID[tid], self.my_color(BY_ID[tid]), save["marks"].get(tid, 0), 96, 46)
            s.blit(art, art.get_rect(center=(86, y)))
            battles, wins, kills, deaths = save["tstats"].get(tid, (0, 0, 0, 0))
            self.text(s, c["name"], 28, (150, y), anchor="midleft", maxw=210)
            for x, value in ((400, ROMAN[c["tier"]]), (490, c["short"]), (580, str(battles)),
                             (680, "%d%%" % round(100 * wins / battles) if battles else "-"), (780, str(kills)),
                             (880, str(deaths))):
                self.text(s, value, 28, (x, y))

    def star(self, x, y, r, on):
        pts = [(x + math.sin(i * math.pi / 5) * (r if i % 2 == 0 else r * 0.45),
                y - math.cos(i * math.pi / 5) * (r if i % 2 == 0 else r * 0.45)) for i in range(10)]
        if on:
            pygame.draw.polygon(self.canvas, (255, 214, 60), pts)
        pygame.draw.polygon(self.canvas, (255, 226, 120) if on else (170, 176, 160), pts, 2)

    def profile_replays(self):
        s, owner = self.canvas, self.accounts.current
        for n, (key, name) in enumerate((("recent", "Последние 10"), ("fav", "Избранные"))):
            if self.button((270 + n * 214, 68, 206, 38), name, 24, self.rtab == key):
                self.rtab, self.page = key, 0
        index = replay_index(owner)
        items = index[:REPLAY_KEEP] if self.rtab == "recent" else [e for e in index if e["fav"]]
        per = 5
        self.pager(494, (len(items) + per - 1) // per)
        if not items:
            self.text(s, "Пока нет боёв. Сыграйте, и бой появится здесь" if self.rtab == "recent"
                      else "Нажмите на звезду возле боя, чтобы сохранить его", 26, (W / 2, 260), maxw=900)
        words = {"win": ("победа", (140, 230, 140)), "loss": ("поражение", (240, 130, 110)),
                 "draw": ("ничья", (200, 210, 220))}
        for i, e in enumerate(items[self.page * per:self.page * per + per]):
            y = 116 + i * 74
            s.blit(self.row_back, (20, y))
            box = pygame.Rect(28, y + 6, 58, 58)
            self.star(box.centerx, box.centery, 24, e["fav"])
            if any(box.collidepoint(q) for q in self.clicked):
                self.clicked = []
                replay_star(owner, e["id"])
                self.audio.play("fix")
            mode = dict((m[0], m[1]) for m in MODES)[e["mode"]]
            self.text(s, mode, 26, (100, y + 20), (240, 214, 90), "midleft", maxw=200)
            self.text(s, e["when"], 20, (100, y + 48), (190, 198, 180), "midleft", maxw=200)
            self.text(s, e["tank"], 26, (320, y + 20), anchor="midleft", maxw=200)
            self.text(s, e["map"], 20, (320, y + 48), (190, 198, 180), "midleft", maxw=200)
            self.text(s, words[e["result"]][0], 26, (600, y + 20), words[e["result"]][1])
            self.text(s, "урон %d, убийств %d" % (e["dealt"], e["kills"]), 20, (620, y + 48), (210, 214, 200))
            if self.button((780, y + 10, 150, 50), "Смотреть", 28):
                self.open_replay(e["id"])
                return

    def open_replay(self, rid):
        data = replay_load(self.accounts.current, rid)
        if not data:
            self.notice = ["Не получилось открыть реплей", 4.0]
            return
        self.rot_cache.clear()
        self.replay = Replay(self, data)
        self.go("replay")

    def replay_screen(self):
        self.replay.run(self.dt)

    def account(self):
        s = self.canvas
        s.fill((34, 40, 34))
        if self.button((14, 12, 140, 48), "< Назад", 30):
            self.go("profile")
            return
        self.text(s, "АККАУНТ: %s" % self.accounts.current, 46, (W / 2, 36), (240, 214, 90))
        if self.button((290, 90, 380, 62), "Сменить аккаунт", 34, sub="выйти из этого"):
            self.accounts.logout()
            self.save = upgrade_save()
            self.note = ""
            self.go("login")
            return
        if self.button((290, 164, 380, 62), "Сменить пароль", 34):
            def change(old, new, repeat):
                error = self.accounts.change_password(old, new, repeat)
                if not error:
                    self.note = "Пароль изменён"
                    self.go("account")
                return error
            self.open_form("Новый пароль", [("Старый", True), ("Новый", True), ("Ещё раз", True)],
                           change, "account")
        if self.button((290, 238, 380, 62), "Сохранить в файл", 34, sub="для переноса на другой телефон"):
            try:
                self.note = "Сохранено: " + self.accounts.export()
            except OSError:
                self.note = "Не удалось записать файл"
        if self.button((290, 392, 380, 62), "Удалить аккаунт", 34, sub="вместе с прогрессом"):
            def remove(password):
                error = self.accounts.delete(password)
                if not error:
                    self.save = upgrade_save()
                    self.note = "Аккаунт удалён"
                    self.go("login")
                return error
            self.open_form("Удаление: введите пароль", [("Пароль", True)], remove, "account")
        self.text(s, self.note, 28, (W / 2, 500), (150, 220, 150))

    def header_back(self, title):
        self.text(self.canvas, title, 48, (W / 2, 36), (240, 214, 90))
        if self.button((14, 12, 140, 48), "< Назад", 30):
            self.back()

    def play_menu(self):
        s, save = self.canvas, self.save
        self.header("ВЫБОР БОЯ")
        for i, (_, name, _) in enumerate(MODES):
            if self.button((60, 84 + i * 76, 360, 66), name, 38, save["mode"] == i):
                save["mode"] = i
        self.text(s, MODES[save["mode"]][2], 28, (690, 170))
        self.text(s, "Карта выбирается случайно", 28, (690, 210), (170, 180, 150))
        busy = self.locked_tank(save["tank_id"])
        if busy:
            self.text(s, "%s ещё в бою. Выберите в ангаре другой танк" % CLASSES[BY_ID[save["tank_id"]]]["name"], 25,
                      (690, 270), (240, 150, 110))
        if self.button((510, 300, 360, 110), "СТАРТ", 66, active=not busy, enabled=not busy):
            store_save()
            self.start_battle(MODES[save["mode"]][0])

    def awards_menu(self):
        self.header("НАГРАДЫ")
        for i, (key, title, desc, coins, _) in enumerate(AWARDS):
            x, y = 20 + i % 2 * 466, 78 + i // 2 * 74
            done = key in self.save["awards"]
            self.button((x, y, 454, 66), "%s  (+%d)" % (title, coins * 4), 30, active=done, enabled=done, sub=desc)

    def settings_menu(self):
        save = self.save
        self.header("НАСТРОЙКИ")
        rows = [("autoaim", "Автонаводка"), ("sound", "Звуки"), ("music", "Музыка"), ("fx", "Много эффектов"),
                ("fps", "Показывать FPS")]
        for i, (key, title) in enumerate(rows):
            if self.button((280, 80 + i * 70, 400, 60), "%s: %s" % (title, "да" if save[key] else "нет"), 34,
                           active=save[key]):
                save[key] = not save[key]
                self.audio.sound_on, self.audio.music_on = save["sound"], save["music"]
                store_save()
        if self.button((280, 432, 400, 56), "%s: %s" % (TR("Язык"), dict(LANGS)[TR.lang]), 34, raw=True):
            self.open_lang()
        self.text(self.canvas, "Растягивание экрана: %s" % ("видеочипом" if self.gpu else "процессором"), 26,
                  (W / 2, 514))

    def start_battle(self, mode):
        if self.locked_tank(self.save["tank_id"]):
            self.go("play")
            return
        self.draw_loading()
        self.rot_cache.clear()
        self.battle = Battle(self, mode, random.randrange(len(MAPS)), 1)
        self.battle.intro = LINEUP_TIME + COUNTDOWN
        self.last_start = mode
        self.aimed = -99.0
        self.go("battle")
        self.clock.tick()
        self.dts = []

    def disc(self, radius, color, alpha):
        key = (radius, color)
        img = self.discs.get(key)
        if img is None:
            img = pygame.Surface((radius * 2, radius * 2)).convert()
            img.fill((255, 0, 255))
            pygame.draw.circle(img, color, (radius, radius), radius)
            pygame.draw.circle(img, (235, 235, 220), (radius, radius), radius, 3)
            img.set_colorkey((255, 0, 255))
            img.set_alpha(alpha)
            self.discs[key] = img
        return img

    def round_button(self, pos, radius, color, ready, frac, label, sub=None, size=None):
        col = color if ready else (86, 84, 80)
        self.canvas.blit(self.disc(radius, col, 190), (pos[0] - radius, pos[1] - radius))
        if 0 < frac < 1:
            pygame.draw.arc(self.canvas, (255, 220, 120),
                            (pos[0] - radius, pos[1] - radius, radius * 2, radius * 2),
                            math.pi / 2 - math.tau * frac, math.pi / 2, 6)
        if sub:
            self.text(self.canvas, label, size or 22, (pos[0], pos[1] - 8), maxw=radius * 2 - 6)
            self.text(self.canvas, sub, size or 21, (pos[0], pos[1] + 11))
        else:
            self.text(self.canvas, label, size or (30 if radius > 50 else 22), pos, maxw=radius * 2 - 6)

    def drum_icons(self, loaded, size):
        """снаряды в барабане значками над кнопкой огня"""
        s = self.canvas
        left, top = min(FIRE_AT[0] - (size * 17 - 5) // 2, W - 10 - size * 17), FIRE_AT[1] - 103
        pygame.draw.rect(s, (24, 28, 26), (left - 7, top - 5, size * 17 + 9, 38), border_radius=9)
        for n in range(size):
            x, full = left + n * 17, n < loaded
            pygame.draw.polygon(s, (214, 120, 60) if full else (78, 78, 74),
                                [(x, top + 10), (x + 6, top), (x + 11, top + 10)])
            pygame.draw.rect(s, (240, 200, 90) if full else (78, 78, 74), (x, top + 10, 12, 18))
            pygame.draw.rect(s, (130, 100, 50) if full else (58, 58, 56), (x, top + 23, 12, 5))

    def touch_ui(self):
        s, b = self.canvas, self.battle
        p = b.player
        sx, sy = STICK_AT  # неподвижный джойстик и его рукоятка
        dx = dy = 0.0
        for f in self.fingers.values():
            if f["role"] == "move":
                dx, dy = f["pos"][0] - sx, f["pos"][1] - sy
            elif f["role"] == "aim":
                ax, ay = f["start"]
                adx, ady = f["pos"][0] - ax, f["pos"][1] - ay
                k = min(1, 65 / (math.hypot(adx, ady) or 1))
                pygame.draw.circle(s, (230, 230, 220), (int(ax), int(ay)), 65, 3)
                s.blit(self.disc(28, (210, 210, 200), 160), (int(ax + adx * k) - 28, int(ay + ady * k) - 28))
        d = math.hypot(dx, dy)
        k = min(1, STICK_R / d) if d else 0
        pygame.draw.circle(s, (230, 230, 220), STICK_AT, STICK_R, 3)
        s.blit(self.disc(30, (210, 210, 200), 160), (int(sx + dx * k) - 30, int(sy + dy * k) - 30))
        ready = p.cool <= 0
        self.round_button(FIRE_AT, 64, (200, 80, 50), ready, 1 - p.cool / max(p.total, 0.1),
                          "ОГОНЬ" if ready else "%.1f" % p.cool)
        if p.drum:
            self.drum_icons(p.loaded or (p.drum if ready else 0), p.drum)
        if p.spec["kind"] == "a":
            self.round_button(SIGHT_AT, 42, (60, 130, 170), True, 0, "ПРИЦЕЛ")
        elif p.spec.get("double"):
            self.round_button(SIGHT_AT, 42, (190, 100, 40) if p.salvo else (60, 130, 170), True, 0,
                              "залп" if p.salvo else "по 1")
            for i, left in enumerate(p.guns):  # перезарядка каждого ствола
                x, y = SIGHT_AT[0] - 46 + i * 48, SIGHT_AT[1] - 70
                pygame.draw.rect(self.canvas, (50, 160, 80) if left <= 0 else (70, 60, 50), (x, y, 44, 22),
                                 border_radius=5)
                self.text(self.canvas, "ОК" if left <= 0 else "%.1f" % left, 20, (x + 22, y + 11))
        if b.mode == "revive":
            self.round_button(SKILL_AT, 42, (60, 120, 200), p.skill_cool <= 0,
                              1 - max(0, p.skill_cool) / SKILLS[p.skill], p.skill,
                              None if p.skill_cool <= 0 else "%d" % math.ceil(p.skill_cool))
        self.round_button(AMMO_AT, 42, ((130, 130, 110), (50, 130, 170), (190, 100, 40))[b.ammo], True, 0,
                          ("обыч.", "брон.", "фугас")[b.ammo], str(b.stock[b.ammo]))
        slot = 0
        for key in b.gear:
            _, label, price, cool, _ = GEAR[key]
            if not cool:
                continue
            left = b.gear_cool[key]
            ready = left <= 0 and (b.save["silver"] >= price or b.save["stock"].get(key, 0) > 0)
            color = (220, 90, 40) if key in ("ext", "auto", "foam") and p.burning > 0 else \
                (70, 150, 90) if b.gear_need_damage(key) else (112, 100, 140)
            self.round_button(GEAR_AT[slot], 40, color, ready, 1 - left / cool, label,
                              None if left <= 0 else "%d" % math.ceil(left), size=22)
            slot += 1

    def intro_frame(self, dt):
        """составы команд, потом отсчёт; бой и его таймер в это время стоят"""
        b, s = self.battle, self.canvas
        b.intro -= dt
        self.fingers.clear()
        self.audio.drive(None)
        if b.intro > COUNTDOWN:
            self.lineup(b)
        else:
            b.draw(s, dt)
            number = str(max(1, math.ceil(b.intro)))
            s.blit(self.disc(80, (30, 36, 30), 200), (W // 2 - 80, H // 2 - 190))
            self.text(s, number, 130, (W / 2, H / 2 - 106), (240, 214, 90))
        if b.intro <= 0:
            b.msg_time = 4.0
        return "battle"

    def lineup(self, b):
        s = self.canvas
        s.fill((30, 36, 32))
        mine = [t for t in b.tanks if t.team == b.player.team]
        foes = [t for t in b.tanks if t.team != b.player.team]
        self.text(s, b.theme["name"], 46, (W / 2, 30), (240, 214, 90))
        self.text(s, "Бой начнётся через %d с" % math.ceil(b.intro - COUNTDOWN), 26, (W / 2, H - 22))
        solo = b.mode == "ffa"
        for side, (title, team, color) in enumerate((("Вы" if solo else "Ваша команда", mine, b.ally_color),
                                                     ("Противники" if solo else "Команда противника", foes,
                                                      b.foe_color))):
            left = 20 + side * 480
            self.text(s, title, 30, (left + 220, 66), shade(color, 1.35), maxw=440)
            if not team:
                self.text(s, "Враги идут волнами", 26, (left + 220, 130), (200, 204, 196), maxw=440)
            step = min(78, 410 // max(1, len(team)))
            for n, t in enumerate(team):
                top = 88 + n * step
                pygame.draw.rect(s, (66, 76, 52) if t.player else (44, 52, 46), (left, top, 440, step - 6),
                                 border_radius=8)
                key = (t.cls, t.color, step)
                art = b.lineup_art.get(key)
                if art is None:
                    hull, tur = self.base_sprite(t.cls, t.color, t.marks)
                    both = hull.copy()
                    both.blit(tur, (0, 0))
                    both = both.subsurface(both.get_bounding_rect())
                    zoom = min(96 / both.get_width(), (step - 10) / both.get_height())
                    art = b.lineup_art[key] = smooth_zoom(both, zoom)
                mid = top + (step - 6) // 2
                s.blit(art, art.get_rect(center=(left + 58, mid)))
                tier = 0 if t.spec is BOSS else t.spec["tier"]
                self.text(s, ROMAN[tier] if tier else "!", 28, (left + 134, mid), (240, 214, 90))
                name = t.spec["name"] if tier else "КОЛОСС"
                if tier and not t.player:
                    self.text(s, t.name, 24, (left + 168, mid - 12), anchor="midleft", maxw=170, raw=True)
                    self.text(s, name, 19, (left + 168, mid + 13), (190, 198, 180), "midleft", maxw=170)
                else:
                    self.text(s, name, 28, (left + 168, mid), anchor="midleft", maxw=170)
                self.text(s, "Вы" if t.player else t.spec["short"], 24, (left + 424, mid),
                          (240, 214, 90) if t.player else (180, 190, 176), "midright", maxw=80)

    def results(self, b):
        """меню после боя: исход, ваши действия, награды и отметка"""
        s, p, st = self.canvas, b.player, b.stats
        s.fill((30, 34, 30))
        title, color = {"win": ("ПОБЕДА", (240, 214, 90)), "loss": ("ПОРАЖЕНИЕ", (230, 100, 80)),
                        "draw": ("НИЧЬЯ", (200, 210, 220))}[b.result]
        self.text(s, title, 84, (W / 2, 42), color)
        self.text(s, "%s.  %s, %s" % (b.reason, p.spec["name"], b.theme["name"]), 26, (W / 2, 86))
        left = [("Нанесено урона", p.dealt), ("Урон по вашему засвету", st["assist"]), ("Уничтожено", p.kills),
                ("Засвечено танков", st["spotted"]), ("Выстрелов", st["shots"]), ("Попаданий", st["hits"]),
                ("Пробитий", st["pens"]), ("Получено урона", st["taken"]), ("Отбито бронёй", st["blocked"])]
        for n, (name, value) in enumerate(left):
            y = 122 + n * 30
            self.text(s, name, 27, (40, y), anchor="midleft")
            self.text(s, "%d" % value, 29, (430, y), anchor="midright")
            s.fill((60, 66, 58), (40, y + 13, 390, 1))
        right = [("Опыт танка: +%d     свободный: +%d" % (b.got_xp, b.got_free), (150, 220, 150)),
                 ("Серебро: +%d   Золото: +%d   Жетоны: +%d" % (b.got_silver, b.got_gold, b.got_tokens),
                  (220, 225, 230))]
        if b.ap_spent:
            right.append(("Бронебойные снаряды: -%d серебра" % b.ap_spent, (240, 150, 120)))
        if b.gear_spent:
            right.append(("Снаряжение: -%d серебра" % b.gear_spent, (240, 150, 120)))
        if b.new_quests or b.new_levels:
            right.append(("Задания: выполнено %d, уровней пасса +%d" % (b.new_quests, b.new_levels), (140, 210, 250)))
        if b.daily:
            right.append(("Первая победа дня: опыт x2", (240, 214, 90)))
        if p.spec["cat"]:
            right.append(("Бонус танка x%s" % CAT_BONUS[p.spec["cat"]], (240, 214, 90)))
        right += [(name, (140, 230, 150)) for name in b.new_awards[:2]]
        for n, (line, col) in enumerate(right[:6]):
            self.text(s, line, 25, (480, 122 + n * 30), col, "midleft")
        if b.moe_info:
            old, new, need, had, now = b.moe_info
            y = 312
            self.text(s, "Отметка на стволе: %.2f%%  (%+.2f%%)" % (new, new - old), 30, (480, y),
                      (110, 225, 110) if new >= old else (240, 100, 90), "midleft")
            s.fill((60, 66, 58), (480, y + 20, 440, 14))
            s.fill((240, 214, 90), (480, y + 20, int(440 * new / 100), 14))
            for level in MARK_LEVELS:
                s.fill((255, 255, 255), (480 + int(4.4 * level), y + 16, 2, 22))
                self.text(s, "%d" % level, 18, (480 + 4.4 * level, y + 46))
            self.text(s, "Чтобы не упала, нужно было: %d урона" % need, 22, (480, y + 68), anchor="midleft")
            for n in range(now):
                draw_symbol(s, p.spec["nation"], 850 + n * 28, y + 68, 11)
            if now > had:
                self.text(s, "Получена новая отметка!", 26, (480, y + 92), (240, 214, 90), "midleft")
        else:
            self.text(s, "Отметки считаются в захвате, командном бою и «каждый за себя»", 20, (480, 330),
                      anchor="midleft")
        if self.button((W / 2 - 290, 448, 270, 72), "Ещё бой", 40, active=True):
            self.start_battle(self.last_start)
        elif self.button((W / 2 + 20, 448, 270, 72), "В ангар", 40):
            self.go("menu")

    # -- усиления и выход из боя
    def card_image(self, key, look):
        """карточка целиком: рисуется один раз для каждого состояния"""
        image = self.cards.get((key, look))
        if image:
            return image
        name, level, about, icon, _ = PERKS[key]
        image = pygame.Surface((206, 290)).convert()
        image.fill(KEY)
        r = image.get_rect()
        fill = {"picked": (66, 74, 52), "open": (32, 38, 50), "poor": (46, 48, 54)}[look]
        pygame.draw.rect(image, fill, r, border_radius=10)
        edge = {"picked": (255, 222, 70), "open": PERK_COLOR[level], "poor": (90, 92, 98)}[look]
        pygame.draw.rect(image, edge, r, 6 if look == "picked" else 2, border_radius=10)
        size = 24 if len(name) < 19 else 20
        self.text(image, name, size, (103, 30), PERK_COLOR[level], maxw=194)
        draw_perk(image, icon, 103, 94, 34)
        dim = (200, 204, 214) if look != "poor" else (130, 132, 140)
        for i, line in enumerate(TR(about).split("|")):
            self.text(image, line, 21, (103, 158 + i * 22), dim, maxw=194)
        if look == "picked":
            self.text(image, "ВЫБРАНО", 24, (103, 232), (255, 222, 70), maxw=194)
        self.text(image, str(PERK_PRICE[level]), 34, (93, 264), (255, 255, 255) if look != "poor" else (130, 132, 140))
        draw_drop(image, 131, 263, 11, (225, 60, 45) if look != "poor" else (110, 70, 70))
        image.set_colorkey(KEY, pygame.RLEACCEL)
        if len(self.cards) > 120:
            self.cards.clear()
        self.cards[key, look] = image
        return image

    def perk_cards(self, b):
        """три карточки, пока танк ждёт возрождения: нажатие выделяет, покупка после отсчёта"""
        s, p = self.canvas, b.player
        self.text(s, "До возвращения в бой", 30, (W / 2, 58), (190, 240, 150))
        self.text(s, "%d" % math.ceil(p.respawn), 76, (W / 2, 102), (170, 250, 110))
        self.text(s, "Выберите усиления", 24, (W / 2, 146), (200, 205, 210))
        spent = sum(PERK_PRICE[PERKS[k][1]] for k in b.chosen)
        budget = int(p.blood + max(0, p.respawn))  # с учётом капель, что набегут за отсчёт
        for n, key in enumerate(b.offer):
            r = pygame.Rect(157 + n * 220, 164, 206, 290)
            price = PERK_PRICE[PERKS[key][1]]
            picked = key in b.chosen
            can = picked or spent + price <= budget
            if can and any(r.collidepoint(q) for q in self.clicked):
                b.chosen.symmetric_difference_update({key})
                self.clicked = []
                picked = key in b.chosen
                self.audio.play("fix")
            s.blit(self.card_image(key, "picked" if picked else "open" if can else "poor"), r)
        self.text(s, "Выбранное купится, когда закончится отсчёт", 22, (W / 2, 472), (200, 205, 210))

    def locked_tank(self, tid):
        return tid in self.save["away"]

    @staticmethod
    def can_leave(b):
        """выйти можно только после окончательной гибели, когда возрождения уже не будет"""
        p = b.player
        return not p.alive and p.respawn <= 0 and b.result is None and (b.mode != "revive" or p.lives <= 0)

    def leave_battle(self):
        """выйти можно только после гибели; танк остаётся в бою до его конца"""
        b = self.battle
        p = b.player
        if not self.can_leave(b) or len(self.away) >= 2:
            return
        p.player, b.muted, b.pending = False, True, None
        # запись на случай, если игру закроют раньше, чем бой закончится
        self.save["away"][b.tid] = dict(until=time.time() + b.time, xp=int(80 + p.dealt / DMG_SCALE * 0.25 + p.kills * 60),
                                        silver=int(300 + p.dealt / DMG_SCALE * 0.4 + p.kills * 150))
        self.away.append([b, self.save, 0.0])
        self.battle = None
        self.audio.drive(None)
        store_save()
        self.go("menu")

    def run_away(self, dt):
        """бои, из которых игрок вышел, идут дальше в обычном темпе"""
        for item in self.away:
            item[2] = min(0.4, item[2] + dt)
        if self.away:  # за кадр считается один шаг одного боя, чтобы меню не тормозило
            item = max(self.away, key=lambda it: it[2])
            if item[2] >= 0.1 and item[0].result is None:
                item[2] -= 0.1
                item[0].update(0.1, (0, 0), None)
        for item in self.away[:]:
            b, save = item[0], item[1]
            if b.result is not None:
                self.away.remove(item)
                save["away"].pop(b.tid, None)
                word = {"win": "победа", "loss": "поражение", "draw": "ничья"}[b.result]
                self.notice = ["%s закончил бой: %s. +%d серебра, +%d опыта"
                               % (CLASSES[BY_ID[b.tid]]["name"], word, b.got_silver, b.got_xp), 8.0]
                store_save()
        live = {item[0].tid for item in self.away if item[1] is self.save}
        for tid, rec in list(self.save["away"].items()):
            if tid not in live and time.time() >= rec["until"]:  # бой дошёл без нас: награда как за поражение
                del self.save["away"][tid]
                self.save["silver"] += rec["silver"]
                self.save["tank_xp"][tid] = self.save["tank_xp"].get(tid, 0) + rec["xp"]
                self.save["battles"] += 1
                row = self.save["tstats"].get(tid, [0, 0, 0, 0])
                self.save["tstats"][tid] = [row[0] + 1] + row[1:]
                if tid in BY_ID:
                    self.notice = ["%s вернулся из боя: +%d серебра, +%d опыта"
                                   % (CLASSES[BY_ID[tid]]["name"], rec["silver"], rec["xp"]), 8.0]
                store_save()

    def battle_frame(self, dt):
        if self.battle.intro > 0:
            return self.intro_frame(dt)
        b = self.battle
        move, aim = self.controls()
        t0 = time.perf_counter()
        b.update(dt, move, aim)
        t1 = time.perf_counter()
        p = b.player
        choosing = b.mode == "revive" and not p.alive and p.respawn > 0 and b.result is None
        if choosing:  # пока выбираются карточки, вместо боя стоит его затемнённый кадр
            if self.snapshot is None:
                b.draw(self.canvas, dt)
                self.snapshot = self.canvas.copy()
                self.snapshot.blit(self.veil, (0, 0))
            self.canvas.blit(self.snapshot, (0, 0))
            b.draw_header(self.canvas)
            b.draw_blood(self.canvas)
        else:
            self.snapshot = None
            b.draw(self.canvas, dt)
        if b.result is not None:
            self.fingers.clear()
            self.audio.drive(None)
            self.results(b)
            return None  # на экране итогов музыка боя не играет
        if p.alive and b.arty_map:
            self.arty_screen()
        elif p.alive:
            self.touch_ui()
        else:
            if b.mode == "revive":
                if p.respawn > 0:
                    self.perk_cards(b)
                elif p.lives <= 0:
                    self.text(self.canvas, "Жизней не осталось", 40, (W / 2, 130), (240, 130, 100))
            if not self.can_leave(b):
                pass
            elif len(self.away) < 2:
                if self.button((W - 206, 10, 192, 46), "Выйти из боя", 30):
                    self.leave_battle()
                    return None
            else:
                self.text(self.canvas, "Уже два танка в боях", 22, (W - 110, 32))
        self.audio.drive(min(1.0, (abs(p.v) + abs(p.w) * 40) / p.speed) if p.alive else None)
        self.smooth(0, t1 - t0)
        self.smooth(1, time.perf_counter() - t1)
        return "battle"

    def smooth(self, i, seconds):
        self.times[i] += (seconds * 1000 - self.times[i]) * 0.05

    def frame(self, dt):
        self.dt = min(dt, 0.1)
        self.events()
        self.anim += dt
        self.run_away(dt)
        track = "menu"
        if self.state == "battle":
            track = self.battle_frame(dt)
        else:
            began = time.perf_counter()
            {"shop": self.shop, "quests": self.quests_menu, "pass": self.pass_menu, "login": self.login, "lang": self.lang, "form": self.draw_form, "profile": self.profile,
             "looks": self.looks, "account": self.account, "replay": self.replay_screen,
             "menu": self.menu, "play": self.play_menu, 
             "hangar": self.hangar, "tree": self.tree, "awards": self.awards_menu, "settings": self.settings_menu}[self.state]()
            self.smooth(0, 0.0)
            self.smooth(1, time.perf_counter() - began)
        self.audio.music(track)
        if self.notice and self.state != "battle":
            self.notice[1] -= dt
            pygame.draw.rect(self.canvas, (40, 54, 70), (130, H - 32, 700, 30), border_radius=8)
            self.text(self.canvas, self.notice[0], 23, (W / 2, H - 17), (240, 214, 90))
            if self.notice[1] <= 0:
                self.notice = None
        fps = self.clock.get_fps()
        slow = self.state == "battle" and 0 < fps < 28 and len(self.dts) > 7
        if self.save["fps"] or slow:  # при тормозах видно, что именно тормозит
            line = "FPS %d" % fps
            line += "  расчёты %d  рисование %d  экран %d мс  %s" % (
                *self.times, "видеочип" if self.gpu else "процессор")
            self.text(self.canvas, line, 22, (10, H - 10), (255, 255, 120), "midleft")
        start = time.perf_counter()
        self.present()
        self.smooth(2, time.perf_counter() - start)

    def run(self):
        while self.running:
            # шаг времени усредняется, чтобы движение не дёргалось
            self.dts = self.dts[-7:] + [min(0.07, self.clock.tick(60) / 1000)]
            self.frame(sum(self.dts) / len(self.dts))
        self.audio.drive(None)
        store_save(self.save)
        pygame.quit()


if __name__ == "__main__":
    Game().run()
    sys.exit()
