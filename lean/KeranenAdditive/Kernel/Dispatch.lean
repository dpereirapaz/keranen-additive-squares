module

public import KeranenAdditive.Kernel.Facts.All

public section

/-! Which chunk theorem covers a given class or base vector (generated). -/

namespace KeranenAdditive.Kern

theorem clos_dispatch_0 (q : Nat) (hq : q < 128) :
    ∃ lo hi data, lo ≤ 4 * q ∧ min (4 * q + 3) 510 < hi ∧ closChunkOK 0 lo hi data = true := by
  rcases Nat.lt_or_ge q 64 with hq64 | hq64
  · rcases Nat.lt_or_ge q 32 with hq32 | hq32
    · rcases Nat.lt_or_ge q 16 with hq16 | hq16
      · rcases Nat.lt_or_ge q 8 with hq8 | hq8
        · rcases Nat.lt_or_ge q 4 with hq4 | hq4
          · rcases Nat.lt_or_ge q 2 with hq2 | hq2
            · rcases Nat.lt_or_ge q 1 with hq1 | hq1
              · obtain rfl : q = 0 := by omega
                exact ⟨0, 4, _, by omega, by omega, ok_clos_0_0⟩
              · obtain rfl : q = 1 := by omega
                exact ⟨4, 8, _, by omega, by omega, ok_clos_0_4⟩
            · rcases Nat.lt_or_ge q 3 with hq3 | hq3
              · obtain rfl : q = 2 := by omega
                exact ⟨8, 12, _, by omega, by omega, ok_clos_0_8⟩
              · obtain rfl : q = 3 := by omega
                exact ⟨12, 16, _, by omega, by omega, ok_clos_0_12⟩
          · rcases Nat.lt_or_ge q 6 with hq6 | hq6
            · rcases Nat.lt_or_ge q 5 with hq5 | hq5
              · obtain rfl : q = 4 := by omega
                exact ⟨16, 20, _, by omega, by omega, ok_clos_0_16⟩
              · obtain rfl : q = 5 := by omega
                exact ⟨20, 24, _, by omega, by omega, ok_clos_0_20⟩
            · rcases Nat.lt_or_ge q 7 with hq7 | hq7
              · obtain rfl : q = 6 := by omega
                exact ⟨24, 28, _, by omega, by omega, ok_clos_0_24⟩
              · obtain rfl : q = 7 := by omega
                exact ⟨28, 32, _, by omega, by omega, ok_clos_0_28⟩
        · rcases Nat.lt_or_ge q 12 with hq12 | hq12
          · rcases Nat.lt_or_ge q 10 with hq10 | hq10
            · rcases Nat.lt_or_ge q 9 with hq9 | hq9
              · obtain rfl : q = 8 := by omega
                exact ⟨32, 36, _, by omega, by omega, ok_clos_0_32⟩
              · obtain rfl : q = 9 := by omega
                exact ⟨36, 40, _, by omega, by omega, ok_clos_0_36⟩
            · rcases Nat.lt_or_ge q 11 with hq11 | hq11
              · obtain rfl : q = 10 := by omega
                exact ⟨40, 44, _, by omega, by omega, ok_clos_0_40⟩
              · obtain rfl : q = 11 := by omega
                exact ⟨44, 48, _, by omega, by omega, ok_clos_0_44⟩
          · rcases Nat.lt_or_ge q 14 with hq14 | hq14
            · rcases Nat.lt_or_ge q 13 with hq13 | hq13
              · obtain rfl : q = 12 := by omega
                exact ⟨48, 52, _, by omega, by omega, ok_clos_0_48⟩
              · obtain rfl : q = 13 := by omega
                exact ⟨52, 56, _, by omega, by omega, ok_clos_0_52⟩
            · rcases Nat.lt_or_ge q 15 with hq15 | hq15
              · obtain rfl : q = 14 := by omega
                exact ⟨56, 60, _, by omega, by omega, ok_clos_0_56⟩
              · obtain rfl : q = 15 := by omega
                exact ⟨60, 64, _, by omega, by omega, ok_clos_0_60⟩
      · rcases Nat.lt_or_ge q 24 with hq24 | hq24
        · rcases Nat.lt_or_ge q 20 with hq20 | hq20
          · rcases Nat.lt_or_ge q 18 with hq18 | hq18
            · rcases Nat.lt_or_ge q 17 with hq17 | hq17
              · obtain rfl : q = 16 := by omega
                exact ⟨64, 68, _, by omega, by omega, ok_clos_0_64⟩
              · obtain rfl : q = 17 := by omega
                exact ⟨68, 72, _, by omega, by omega, ok_clos_0_68⟩
            · rcases Nat.lt_or_ge q 19 with hq19 | hq19
              · obtain rfl : q = 18 := by omega
                exact ⟨72, 76, _, by omega, by omega, ok_clos_0_72⟩
              · obtain rfl : q = 19 := by omega
                exact ⟨76, 80, _, by omega, by omega, ok_clos_0_76⟩
          · rcases Nat.lt_or_ge q 22 with hq22 | hq22
            · rcases Nat.lt_or_ge q 21 with hq21 | hq21
              · obtain rfl : q = 20 := by omega
                exact ⟨80, 84, _, by omega, by omega, ok_clos_0_80⟩
              · obtain rfl : q = 21 := by omega
                exact ⟨84, 88, _, by omega, by omega, ok_clos_0_84⟩
            · rcases Nat.lt_or_ge q 23 with hq23 | hq23
              · obtain rfl : q = 22 := by omega
                exact ⟨88, 92, _, by omega, by omega, ok_clos_0_88⟩
              · obtain rfl : q = 23 := by omega
                exact ⟨92, 96, _, by omega, by omega, ok_clos_0_92⟩
        · rcases Nat.lt_or_ge q 28 with hq28 | hq28
          · rcases Nat.lt_or_ge q 26 with hq26 | hq26
            · rcases Nat.lt_or_ge q 25 with hq25 | hq25
              · obtain rfl : q = 24 := by omega
                exact ⟨96, 100, _, by omega, by omega, ok_clos_0_96⟩
              · obtain rfl : q = 25 := by omega
                exact ⟨100, 104, _, by omega, by omega, ok_clos_0_100⟩
            · rcases Nat.lt_or_ge q 27 with hq27 | hq27
              · obtain rfl : q = 26 := by omega
                exact ⟨104, 108, _, by omega, by omega, ok_clos_0_104⟩
              · obtain rfl : q = 27 := by omega
                exact ⟨108, 112, _, by omega, by omega, ok_clos_0_108⟩
          · rcases Nat.lt_or_ge q 30 with hq30 | hq30
            · rcases Nat.lt_or_ge q 29 with hq29 | hq29
              · obtain rfl : q = 28 := by omega
                exact ⟨112, 116, _, by omega, by omega, ok_clos_0_112⟩
              · obtain rfl : q = 29 := by omega
                exact ⟨116, 120, _, by omega, by omega, ok_clos_0_116⟩
            · rcases Nat.lt_or_ge q 31 with hq31 | hq31
              · obtain rfl : q = 30 := by omega
                exact ⟨120, 124, _, by omega, by omega, ok_clos_0_120⟩
              · obtain rfl : q = 31 := by omega
                exact ⟨124, 128, _, by omega, by omega, ok_clos_0_124⟩
    · rcases Nat.lt_or_ge q 48 with hq48 | hq48
      · rcases Nat.lt_or_ge q 40 with hq40 | hq40
        · rcases Nat.lt_or_ge q 36 with hq36 | hq36
          · rcases Nat.lt_or_ge q 34 with hq34 | hq34
            · rcases Nat.lt_or_ge q 33 with hq33 | hq33
              · obtain rfl : q = 32 := by omega
                exact ⟨128, 132, _, by omega, by omega, ok_clos_0_128⟩
              · obtain rfl : q = 33 := by omega
                exact ⟨132, 136, _, by omega, by omega, ok_clos_0_132⟩
            · rcases Nat.lt_or_ge q 35 with hq35 | hq35
              · obtain rfl : q = 34 := by omega
                exact ⟨136, 140, _, by omega, by omega, ok_clos_0_136⟩
              · obtain rfl : q = 35 := by omega
                exact ⟨140, 144, _, by omega, by omega, ok_clos_0_140⟩
          · rcases Nat.lt_or_ge q 38 with hq38 | hq38
            · rcases Nat.lt_or_ge q 37 with hq37 | hq37
              · obtain rfl : q = 36 := by omega
                exact ⟨144, 148, _, by omega, by omega, ok_clos_0_144⟩
              · obtain rfl : q = 37 := by omega
                exact ⟨148, 152, _, by omega, by omega, ok_clos_0_148⟩
            · rcases Nat.lt_or_ge q 39 with hq39 | hq39
              · obtain rfl : q = 38 := by omega
                exact ⟨152, 156, _, by omega, by omega, ok_clos_0_152⟩
              · obtain rfl : q = 39 := by omega
                exact ⟨156, 160, _, by omega, by omega, ok_clos_0_156⟩
        · rcases Nat.lt_or_ge q 44 with hq44 | hq44
          · rcases Nat.lt_or_ge q 42 with hq42 | hq42
            · rcases Nat.lt_or_ge q 41 with hq41 | hq41
              · obtain rfl : q = 40 := by omega
                exact ⟨160, 164, _, by omega, by omega, ok_clos_0_160⟩
              · obtain rfl : q = 41 := by omega
                exact ⟨164, 168, _, by omega, by omega, ok_clos_0_164⟩
            · rcases Nat.lt_or_ge q 43 with hq43 | hq43
              · obtain rfl : q = 42 := by omega
                exact ⟨168, 172, _, by omega, by omega, ok_clos_0_168⟩
              · obtain rfl : q = 43 := by omega
                exact ⟨172, 176, _, by omega, by omega, ok_clos_0_172⟩
          · rcases Nat.lt_or_ge q 46 with hq46 | hq46
            · rcases Nat.lt_or_ge q 45 with hq45 | hq45
              · obtain rfl : q = 44 := by omega
                exact ⟨176, 180, _, by omega, by omega, ok_clos_0_176⟩
              · obtain rfl : q = 45 := by omega
                exact ⟨180, 184, _, by omega, by omega, ok_clos_0_180⟩
            · rcases Nat.lt_or_ge q 47 with hq47 | hq47
              · obtain rfl : q = 46 := by omega
                exact ⟨184, 188, _, by omega, by omega, ok_clos_0_184⟩
              · obtain rfl : q = 47 := by omega
                exact ⟨188, 192, _, by omega, by omega, ok_clos_0_188⟩
      · rcases Nat.lt_or_ge q 56 with hq56 | hq56
        · rcases Nat.lt_or_ge q 52 with hq52 | hq52
          · rcases Nat.lt_or_ge q 50 with hq50 | hq50
            · rcases Nat.lt_or_ge q 49 with hq49 | hq49
              · obtain rfl : q = 48 := by omega
                exact ⟨192, 196, _, by omega, by omega, ok_clos_0_192⟩
              · obtain rfl : q = 49 := by omega
                exact ⟨196, 200, _, by omega, by omega, ok_clos_0_196⟩
            · rcases Nat.lt_or_ge q 51 with hq51 | hq51
              · obtain rfl : q = 50 := by omega
                exact ⟨200, 204, _, by omega, by omega, ok_clos_0_200⟩
              · obtain rfl : q = 51 := by omega
                exact ⟨204, 208, _, by omega, by omega, ok_clos_0_204⟩
          · rcases Nat.lt_or_ge q 54 with hq54 | hq54
            · rcases Nat.lt_or_ge q 53 with hq53 | hq53
              · obtain rfl : q = 52 := by omega
                exact ⟨208, 212, _, by omega, by omega, ok_clos_0_208⟩
              · obtain rfl : q = 53 := by omega
                exact ⟨212, 216, _, by omega, by omega, ok_clos_0_212⟩
            · rcases Nat.lt_or_ge q 55 with hq55 | hq55
              · obtain rfl : q = 54 := by omega
                exact ⟨216, 220, _, by omega, by omega, ok_clos_0_216⟩
              · obtain rfl : q = 55 := by omega
                exact ⟨220, 224, _, by omega, by omega, ok_clos_0_220⟩
        · rcases Nat.lt_or_ge q 60 with hq60 | hq60
          · rcases Nat.lt_or_ge q 58 with hq58 | hq58
            · rcases Nat.lt_or_ge q 57 with hq57 | hq57
              · obtain rfl : q = 56 := by omega
                exact ⟨224, 228, _, by omega, by omega, ok_clos_0_224⟩
              · obtain rfl : q = 57 := by omega
                exact ⟨228, 232, _, by omega, by omega, ok_clos_0_228⟩
            · rcases Nat.lt_or_ge q 59 with hq59 | hq59
              · obtain rfl : q = 58 := by omega
                exact ⟨232, 236, _, by omega, by omega, ok_clos_0_232⟩
              · obtain rfl : q = 59 := by omega
                exact ⟨236, 240, _, by omega, by omega, ok_clos_0_236⟩
          · rcases Nat.lt_or_ge q 62 with hq62 | hq62
            · rcases Nat.lt_or_ge q 61 with hq61 | hq61
              · obtain rfl : q = 60 := by omega
                exact ⟨240, 244, _, by omega, by omega, ok_clos_0_240⟩
              · obtain rfl : q = 61 := by omega
                exact ⟨244, 248, _, by omega, by omega, ok_clos_0_244⟩
            · rcases Nat.lt_or_ge q 63 with hq63 | hq63
              · obtain rfl : q = 62 := by omega
                exact ⟨248, 252, _, by omega, by omega, ok_clos_0_248⟩
              · obtain rfl : q = 63 := by omega
                exact ⟨252, 256, _, by omega, by omega, ok_clos_0_252⟩
  · rcases Nat.lt_or_ge q 96 with hq96 | hq96
    · rcases Nat.lt_or_ge q 80 with hq80 | hq80
      · rcases Nat.lt_or_ge q 72 with hq72 | hq72
        · rcases Nat.lt_or_ge q 68 with hq68 | hq68
          · rcases Nat.lt_or_ge q 66 with hq66 | hq66
            · rcases Nat.lt_or_ge q 65 with hq65 | hq65
              · obtain rfl : q = 64 := by omega
                exact ⟨256, 260, _, by omega, by omega, ok_clos_0_256⟩
              · obtain rfl : q = 65 := by omega
                exact ⟨260, 264, _, by omega, by omega, ok_clos_0_260⟩
            · rcases Nat.lt_or_ge q 67 with hq67 | hq67
              · obtain rfl : q = 66 := by omega
                exact ⟨264, 268, _, by omega, by omega, ok_clos_0_264⟩
              · obtain rfl : q = 67 := by omega
                exact ⟨268, 272, _, by omega, by omega, ok_clos_0_268⟩
          · rcases Nat.lt_or_ge q 70 with hq70 | hq70
            · rcases Nat.lt_or_ge q 69 with hq69 | hq69
              · obtain rfl : q = 68 := by omega
                exact ⟨272, 276, _, by omega, by omega, ok_clos_0_272⟩
              · obtain rfl : q = 69 := by omega
                exact ⟨276, 280, _, by omega, by omega, ok_clos_0_276⟩
            · rcases Nat.lt_or_ge q 71 with hq71 | hq71
              · obtain rfl : q = 70 := by omega
                exact ⟨280, 284, _, by omega, by omega, ok_clos_0_280⟩
              · obtain rfl : q = 71 := by omega
                exact ⟨284, 288, _, by omega, by omega, ok_clos_0_284⟩
        · rcases Nat.lt_or_ge q 76 with hq76 | hq76
          · rcases Nat.lt_or_ge q 74 with hq74 | hq74
            · rcases Nat.lt_or_ge q 73 with hq73 | hq73
              · obtain rfl : q = 72 := by omega
                exact ⟨288, 292, _, by omega, by omega, ok_clos_0_288⟩
              · obtain rfl : q = 73 := by omega
                exact ⟨292, 296, _, by omega, by omega, ok_clos_0_292⟩
            · rcases Nat.lt_or_ge q 75 with hq75 | hq75
              · obtain rfl : q = 74 := by omega
                exact ⟨296, 300, _, by omega, by omega, ok_clos_0_296⟩
              · obtain rfl : q = 75 := by omega
                exact ⟨300, 304, _, by omega, by omega, ok_clos_0_300⟩
          · rcases Nat.lt_or_ge q 78 with hq78 | hq78
            · rcases Nat.lt_or_ge q 77 with hq77 | hq77
              · obtain rfl : q = 76 := by omega
                exact ⟨304, 308, _, by omega, by omega, ok_clos_0_304⟩
              · obtain rfl : q = 77 := by omega
                exact ⟨308, 312, _, by omega, by omega, ok_clos_0_308⟩
            · rcases Nat.lt_or_ge q 79 with hq79 | hq79
              · obtain rfl : q = 78 := by omega
                exact ⟨312, 316, _, by omega, by omega, ok_clos_0_312⟩
              · obtain rfl : q = 79 := by omega
                exact ⟨316, 320, _, by omega, by omega, ok_clos_0_316⟩
      · rcases Nat.lt_or_ge q 88 with hq88 | hq88
        · rcases Nat.lt_or_ge q 84 with hq84 | hq84
          · rcases Nat.lt_or_ge q 82 with hq82 | hq82
            · rcases Nat.lt_or_ge q 81 with hq81 | hq81
              · obtain rfl : q = 80 := by omega
                exact ⟨320, 324, _, by omega, by omega, ok_clos_0_320⟩
              · obtain rfl : q = 81 := by omega
                exact ⟨324, 328, _, by omega, by omega, ok_clos_0_324⟩
            · rcases Nat.lt_or_ge q 83 with hq83 | hq83
              · obtain rfl : q = 82 := by omega
                exact ⟨328, 332, _, by omega, by omega, ok_clos_0_328⟩
              · obtain rfl : q = 83 := by omega
                exact ⟨332, 336, _, by omega, by omega, ok_clos_0_332⟩
          · rcases Nat.lt_or_ge q 86 with hq86 | hq86
            · rcases Nat.lt_or_ge q 85 with hq85 | hq85
              · obtain rfl : q = 84 := by omega
                exact ⟨336, 340, _, by omega, by omega, ok_clos_0_336⟩
              · obtain rfl : q = 85 := by omega
                exact ⟨340, 344, _, by omega, by omega, ok_clos_0_340⟩
            · rcases Nat.lt_or_ge q 87 with hq87 | hq87
              · obtain rfl : q = 86 := by omega
                exact ⟨344, 348, _, by omega, by omega, ok_clos_0_344⟩
              · obtain rfl : q = 87 := by omega
                exact ⟨348, 352, _, by omega, by omega, ok_clos_0_348⟩
        · rcases Nat.lt_or_ge q 92 with hq92 | hq92
          · rcases Nat.lt_or_ge q 90 with hq90 | hq90
            · rcases Nat.lt_or_ge q 89 with hq89 | hq89
              · obtain rfl : q = 88 := by omega
                exact ⟨352, 356, _, by omega, by omega, ok_clos_0_352⟩
              · obtain rfl : q = 89 := by omega
                exact ⟨356, 360, _, by omega, by omega, ok_clos_0_356⟩
            · rcases Nat.lt_or_ge q 91 with hq91 | hq91
              · obtain rfl : q = 90 := by omega
                exact ⟨360, 364, _, by omega, by omega, ok_clos_0_360⟩
              · obtain rfl : q = 91 := by omega
                exact ⟨364, 368, _, by omega, by omega, ok_clos_0_364⟩
          · rcases Nat.lt_or_ge q 94 with hq94 | hq94
            · rcases Nat.lt_or_ge q 93 with hq93 | hq93
              · obtain rfl : q = 92 := by omega
                exact ⟨368, 372, _, by omega, by omega, ok_clos_0_368⟩
              · obtain rfl : q = 93 := by omega
                exact ⟨372, 376, _, by omega, by omega, ok_clos_0_372⟩
            · rcases Nat.lt_or_ge q 95 with hq95 | hq95
              · obtain rfl : q = 94 := by omega
                exact ⟨376, 380, _, by omega, by omega, ok_clos_0_376⟩
              · obtain rfl : q = 95 := by omega
                exact ⟨380, 384, _, by omega, by omega, ok_clos_0_380⟩
    · rcases Nat.lt_or_ge q 112 with hq112 | hq112
      · rcases Nat.lt_or_ge q 104 with hq104 | hq104
        · rcases Nat.lt_or_ge q 100 with hq100 | hq100
          · rcases Nat.lt_or_ge q 98 with hq98 | hq98
            · rcases Nat.lt_or_ge q 97 with hq97 | hq97
              · obtain rfl : q = 96 := by omega
                exact ⟨384, 388, _, by omega, by omega, ok_clos_0_384⟩
              · obtain rfl : q = 97 := by omega
                exact ⟨388, 392, _, by omega, by omega, ok_clos_0_388⟩
            · rcases Nat.lt_or_ge q 99 with hq99 | hq99
              · obtain rfl : q = 98 := by omega
                exact ⟨392, 396, _, by omega, by omega, ok_clos_0_392⟩
              · obtain rfl : q = 99 := by omega
                exact ⟨396, 400, _, by omega, by omega, ok_clos_0_396⟩
          · rcases Nat.lt_or_ge q 102 with hq102 | hq102
            · rcases Nat.lt_or_ge q 101 with hq101 | hq101
              · obtain rfl : q = 100 := by omega
                exact ⟨400, 404, _, by omega, by omega, ok_clos_0_400⟩
              · obtain rfl : q = 101 := by omega
                exact ⟨404, 408, _, by omega, by omega, ok_clos_0_404⟩
            · rcases Nat.lt_or_ge q 103 with hq103 | hq103
              · obtain rfl : q = 102 := by omega
                exact ⟨408, 412, _, by omega, by omega, ok_clos_0_408⟩
              · obtain rfl : q = 103 := by omega
                exact ⟨412, 416, _, by omega, by omega, ok_clos_0_412⟩
        · rcases Nat.lt_or_ge q 108 with hq108 | hq108
          · rcases Nat.lt_or_ge q 106 with hq106 | hq106
            · rcases Nat.lt_or_ge q 105 with hq105 | hq105
              · obtain rfl : q = 104 := by omega
                exact ⟨416, 420, _, by omega, by omega, ok_clos_0_416⟩
              · obtain rfl : q = 105 := by omega
                exact ⟨420, 424, _, by omega, by omega, ok_clos_0_420⟩
            · rcases Nat.lt_or_ge q 107 with hq107 | hq107
              · obtain rfl : q = 106 := by omega
                exact ⟨424, 428, _, by omega, by omega, ok_clos_0_424⟩
              · obtain rfl : q = 107 := by omega
                exact ⟨428, 432, _, by omega, by omega, ok_clos_0_428⟩
          · rcases Nat.lt_or_ge q 110 with hq110 | hq110
            · rcases Nat.lt_or_ge q 109 with hq109 | hq109
              · obtain rfl : q = 108 := by omega
                exact ⟨432, 436, _, by omega, by omega, ok_clos_0_432⟩
              · obtain rfl : q = 109 := by omega
                exact ⟨436, 440, _, by omega, by omega, ok_clos_0_436⟩
            · rcases Nat.lt_or_ge q 111 with hq111 | hq111
              · obtain rfl : q = 110 := by omega
                exact ⟨440, 444, _, by omega, by omega, ok_clos_0_440⟩
              · obtain rfl : q = 111 := by omega
                exact ⟨444, 448, _, by omega, by omega, ok_clos_0_444⟩
      · rcases Nat.lt_or_ge q 120 with hq120 | hq120
        · rcases Nat.lt_or_ge q 116 with hq116 | hq116
          · rcases Nat.lt_or_ge q 114 with hq114 | hq114
            · rcases Nat.lt_or_ge q 113 with hq113 | hq113
              · obtain rfl : q = 112 := by omega
                exact ⟨448, 452, _, by omega, by omega, ok_clos_0_448⟩
              · obtain rfl : q = 113 := by omega
                exact ⟨452, 456, _, by omega, by omega, ok_clos_0_452⟩
            · rcases Nat.lt_or_ge q 115 with hq115 | hq115
              · obtain rfl : q = 114 := by omega
                exact ⟨456, 460, _, by omega, by omega, ok_clos_0_456⟩
              · obtain rfl : q = 115 := by omega
                exact ⟨460, 464, _, by omega, by omega, ok_clos_0_460⟩
          · rcases Nat.lt_or_ge q 118 with hq118 | hq118
            · rcases Nat.lt_or_ge q 117 with hq117 | hq117
              · obtain rfl : q = 116 := by omega
                exact ⟨464, 468, _, by omega, by omega, ok_clos_0_464⟩
              · obtain rfl : q = 117 := by omega
                exact ⟨468, 472, _, by omega, by omega, ok_clos_0_468⟩
            · rcases Nat.lt_or_ge q 119 with hq119 | hq119
              · obtain rfl : q = 118 := by omega
                exact ⟨472, 476, _, by omega, by omega, ok_clos_0_472⟩
              · obtain rfl : q = 119 := by omega
                exact ⟨476, 480, _, by omega, by omega, ok_clos_0_476⟩
        · rcases Nat.lt_or_ge q 124 with hq124 | hq124
          · rcases Nat.lt_or_ge q 122 with hq122 | hq122
            · rcases Nat.lt_or_ge q 121 with hq121 | hq121
              · obtain rfl : q = 120 := by omega
                exact ⟨480, 484, _, by omega, by omega, ok_clos_0_480⟩
              · obtain rfl : q = 121 := by omega
                exact ⟨484, 488, _, by omega, by omega, ok_clos_0_484⟩
            · rcases Nat.lt_or_ge q 123 with hq123 | hq123
              · obtain rfl : q = 122 := by omega
                exact ⟨488, 492, _, by omega, by omega, ok_clos_0_488⟩
              · obtain rfl : q = 123 := by omega
                exact ⟨492, 496, _, by omega, by omega, ok_clos_0_492⟩
          · rcases Nat.lt_or_ge q 126 with hq126 | hq126
            · rcases Nat.lt_or_ge q 125 with hq125 | hq125
              · obtain rfl : q = 124 := by omega
                exact ⟨496, 500, _, by omega, by omega, ok_clos_0_496⟩
              · obtain rfl : q = 125 := by omega
                exact ⟨500, 504, _, by omega, by omega, ok_clos_0_500⟩
            · rcases Nat.lt_or_ge q 127 with hq127 | hq127
              · obtain rfl : q = 126 := by omega
                exact ⟨504, 508, _, by omega, by omega, ok_clos_0_504⟩
              · obtain rfl : q = 127 := by omega
                exact ⟨508, 511, _, by omega, by omega, ok_clos_0_508⟩

theorem clos_dispatch_1 (q : Nat) (hq : q < 128) :
    ∃ lo hi data, lo ≤ 4 * q ∧ min (4 * q + 3) 510 < hi ∧ closChunkOK 1 lo hi data = true := by
  rcases Nat.lt_or_ge q 64 with hq64 | hq64
  · rcases Nat.lt_or_ge q 32 with hq32 | hq32
    · rcases Nat.lt_or_ge q 16 with hq16 | hq16
      · rcases Nat.lt_or_ge q 8 with hq8 | hq8
        · rcases Nat.lt_or_ge q 4 with hq4 | hq4
          · rcases Nat.lt_or_ge q 2 with hq2 | hq2
            · rcases Nat.lt_or_ge q 1 with hq1 | hq1
              · obtain rfl : q = 0 := by omega
                exact ⟨0, 4, _, by omega, by omega, ok_clos_1_0⟩
              · obtain rfl : q = 1 := by omega
                exact ⟨4, 8, _, by omega, by omega, ok_clos_1_4⟩
            · rcases Nat.lt_or_ge q 3 with hq3 | hq3
              · obtain rfl : q = 2 := by omega
                exact ⟨8, 12, _, by omega, by omega, ok_clos_1_8⟩
              · obtain rfl : q = 3 := by omega
                exact ⟨12, 16, _, by omega, by omega, ok_clos_1_12⟩
          · rcases Nat.lt_or_ge q 6 with hq6 | hq6
            · rcases Nat.lt_or_ge q 5 with hq5 | hq5
              · obtain rfl : q = 4 := by omega
                exact ⟨16, 20, _, by omega, by omega, ok_clos_1_16⟩
              · obtain rfl : q = 5 := by omega
                exact ⟨20, 24, _, by omega, by omega, ok_clos_1_20⟩
            · rcases Nat.lt_or_ge q 7 with hq7 | hq7
              · obtain rfl : q = 6 := by omega
                exact ⟨24, 28, _, by omega, by omega, ok_clos_1_24⟩
              · obtain rfl : q = 7 := by omega
                exact ⟨28, 32, _, by omega, by omega, ok_clos_1_28⟩
        · rcases Nat.lt_or_ge q 12 with hq12 | hq12
          · rcases Nat.lt_or_ge q 10 with hq10 | hq10
            · rcases Nat.lt_or_ge q 9 with hq9 | hq9
              · obtain rfl : q = 8 := by omega
                exact ⟨32, 36, _, by omega, by omega, ok_clos_1_32⟩
              · obtain rfl : q = 9 := by omega
                exact ⟨36, 40, _, by omega, by omega, ok_clos_1_36⟩
            · rcases Nat.lt_or_ge q 11 with hq11 | hq11
              · obtain rfl : q = 10 := by omega
                exact ⟨40, 44, _, by omega, by omega, ok_clos_1_40⟩
              · obtain rfl : q = 11 := by omega
                exact ⟨44, 48, _, by omega, by omega, ok_clos_1_44⟩
          · rcases Nat.lt_or_ge q 14 with hq14 | hq14
            · rcases Nat.lt_or_ge q 13 with hq13 | hq13
              · obtain rfl : q = 12 := by omega
                exact ⟨48, 52, _, by omega, by omega, ok_clos_1_48⟩
              · obtain rfl : q = 13 := by omega
                exact ⟨52, 56, _, by omega, by omega, ok_clos_1_52⟩
            · rcases Nat.lt_or_ge q 15 with hq15 | hq15
              · obtain rfl : q = 14 := by omega
                exact ⟨56, 60, _, by omega, by omega, ok_clos_1_56⟩
              · obtain rfl : q = 15 := by omega
                exact ⟨60, 64, _, by omega, by omega, ok_clos_1_60⟩
      · rcases Nat.lt_or_ge q 24 with hq24 | hq24
        · rcases Nat.lt_or_ge q 20 with hq20 | hq20
          · rcases Nat.lt_or_ge q 18 with hq18 | hq18
            · rcases Nat.lt_or_ge q 17 with hq17 | hq17
              · obtain rfl : q = 16 := by omega
                exact ⟨64, 68, _, by omega, by omega, ok_clos_1_64⟩
              · obtain rfl : q = 17 := by omega
                exact ⟨68, 72, _, by omega, by omega, ok_clos_1_68⟩
            · rcases Nat.lt_or_ge q 19 with hq19 | hq19
              · obtain rfl : q = 18 := by omega
                exact ⟨72, 76, _, by omega, by omega, ok_clos_1_72⟩
              · obtain rfl : q = 19 := by omega
                exact ⟨76, 80, _, by omega, by omega, ok_clos_1_76⟩
          · rcases Nat.lt_or_ge q 22 with hq22 | hq22
            · rcases Nat.lt_or_ge q 21 with hq21 | hq21
              · obtain rfl : q = 20 := by omega
                exact ⟨80, 84, _, by omega, by omega, ok_clos_1_80⟩
              · obtain rfl : q = 21 := by omega
                exact ⟨84, 88, _, by omega, by omega, ok_clos_1_84⟩
            · rcases Nat.lt_or_ge q 23 with hq23 | hq23
              · obtain rfl : q = 22 := by omega
                exact ⟨88, 92, _, by omega, by omega, ok_clos_1_88⟩
              · obtain rfl : q = 23 := by omega
                exact ⟨92, 96, _, by omega, by omega, ok_clos_1_92⟩
        · rcases Nat.lt_or_ge q 28 with hq28 | hq28
          · rcases Nat.lt_or_ge q 26 with hq26 | hq26
            · rcases Nat.lt_or_ge q 25 with hq25 | hq25
              · obtain rfl : q = 24 := by omega
                exact ⟨96, 100, _, by omega, by omega, ok_clos_1_96⟩
              · obtain rfl : q = 25 := by omega
                exact ⟨100, 104, _, by omega, by omega, ok_clos_1_100⟩
            · rcases Nat.lt_or_ge q 27 with hq27 | hq27
              · obtain rfl : q = 26 := by omega
                exact ⟨104, 108, _, by omega, by omega, ok_clos_1_104⟩
              · obtain rfl : q = 27 := by omega
                exact ⟨108, 112, _, by omega, by omega, ok_clos_1_108⟩
          · rcases Nat.lt_or_ge q 30 with hq30 | hq30
            · rcases Nat.lt_or_ge q 29 with hq29 | hq29
              · obtain rfl : q = 28 := by omega
                exact ⟨112, 116, _, by omega, by omega, ok_clos_1_112⟩
              · obtain rfl : q = 29 := by omega
                exact ⟨116, 120, _, by omega, by omega, ok_clos_1_116⟩
            · rcases Nat.lt_or_ge q 31 with hq31 | hq31
              · obtain rfl : q = 30 := by omega
                exact ⟨120, 124, _, by omega, by omega, ok_clos_1_120⟩
              · obtain rfl : q = 31 := by omega
                exact ⟨124, 128, _, by omega, by omega, ok_clos_1_124⟩
    · rcases Nat.lt_or_ge q 48 with hq48 | hq48
      · rcases Nat.lt_or_ge q 40 with hq40 | hq40
        · rcases Nat.lt_or_ge q 36 with hq36 | hq36
          · rcases Nat.lt_or_ge q 34 with hq34 | hq34
            · rcases Nat.lt_or_ge q 33 with hq33 | hq33
              · obtain rfl : q = 32 := by omega
                exact ⟨128, 132, _, by omega, by omega, ok_clos_1_128⟩
              · obtain rfl : q = 33 := by omega
                exact ⟨132, 136, _, by omega, by omega, ok_clos_1_132⟩
            · rcases Nat.lt_or_ge q 35 with hq35 | hq35
              · obtain rfl : q = 34 := by omega
                exact ⟨136, 140, _, by omega, by omega, ok_clos_1_136⟩
              · obtain rfl : q = 35 := by omega
                exact ⟨140, 144, _, by omega, by omega, ok_clos_1_140⟩
          · rcases Nat.lt_or_ge q 38 with hq38 | hq38
            · rcases Nat.lt_or_ge q 37 with hq37 | hq37
              · obtain rfl : q = 36 := by omega
                exact ⟨144, 148, _, by omega, by omega, ok_clos_1_144⟩
              · obtain rfl : q = 37 := by omega
                exact ⟨148, 152, _, by omega, by omega, ok_clos_1_148⟩
            · rcases Nat.lt_or_ge q 39 with hq39 | hq39
              · obtain rfl : q = 38 := by omega
                exact ⟨152, 156, _, by omega, by omega, ok_clos_1_152⟩
              · obtain rfl : q = 39 := by omega
                exact ⟨156, 160, _, by omega, by omega, ok_clos_1_156⟩
        · rcases Nat.lt_or_ge q 44 with hq44 | hq44
          · rcases Nat.lt_or_ge q 42 with hq42 | hq42
            · rcases Nat.lt_or_ge q 41 with hq41 | hq41
              · obtain rfl : q = 40 := by omega
                exact ⟨160, 164, _, by omega, by omega, ok_clos_1_160⟩
              · obtain rfl : q = 41 := by omega
                exact ⟨164, 168, _, by omega, by omega, ok_clos_1_164⟩
            · rcases Nat.lt_or_ge q 43 with hq43 | hq43
              · obtain rfl : q = 42 := by omega
                exact ⟨168, 172, _, by omega, by omega, ok_clos_1_168⟩
              · obtain rfl : q = 43 := by omega
                exact ⟨172, 176, _, by omega, by omega, ok_clos_1_172⟩
          · rcases Nat.lt_or_ge q 46 with hq46 | hq46
            · rcases Nat.lt_or_ge q 45 with hq45 | hq45
              · obtain rfl : q = 44 := by omega
                exact ⟨176, 180, _, by omega, by omega, ok_clos_1_176⟩
              · obtain rfl : q = 45 := by omega
                exact ⟨180, 184, _, by omega, by omega, ok_clos_1_180⟩
            · rcases Nat.lt_or_ge q 47 with hq47 | hq47
              · obtain rfl : q = 46 := by omega
                exact ⟨184, 188, _, by omega, by omega, ok_clos_1_184⟩
              · obtain rfl : q = 47 := by omega
                exact ⟨188, 192, _, by omega, by omega, ok_clos_1_188⟩
      · rcases Nat.lt_or_ge q 56 with hq56 | hq56
        · rcases Nat.lt_or_ge q 52 with hq52 | hq52
          · rcases Nat.lt_or_ge q 50 with hq50 | hq50
            · rcases Nat.lt_or_ge q 49 with hq49 | hq49
              · obtain rfl : q = 48 := by omega
                exact ⟨192, 196, _, by omega, by omega, ok_clos_1_192⟩
              · obtain rfl : q = 49 := by omega
                exact ⟨196, 200, _, by omega, by omega, ok_clos_1_196⟩
            · rcases Nat.lt_or_ge q 51 with hq51 | hq51
              · obtain rfl : q = 50 := by omega
                exact ⟨200, 204, _, by omega, by omega, ok_clos_1_200⟩
              · obtain rfl : q = 51 := by omega
                exact ⟨204, 208, _, by omega, by omega, ok_clos_1_204⟩
          · rcases Nat.lt_or_ge q 54 with hq54 | hq54
            · rcases Nat.lt_or_ge q 53 with hq53 | hq53
              · obtain rfl : q = 52 := by omega
                exact ⟨208, 212, _, by omega, by omega, ok_clos_1_208⟩
              · obtain rfl : q = 53 := by omega
                exact ⟨212, 216, _, by omega, by omega, ok_clos_1_212⟩
            · rcases Nat.lt_or_ge q 55 with hq55 | hq55
              · obtain rfl : q = 54 := by omega
                exact ⟨216, 220, _, by omega, by omega, ok_clos_1_216⟩
              · obtain rfl : q = 55 := by omega
                exact ⟨220, 224, _, by omega, by omega, ok_clos_1_220⟩
        · rcases Nat.lt_or_ge q 60 with hq60 | hq60
          · rcases Nat.lt_or_ge q 58 with hq58 | hq58
            · rcases Nat.lt_or_ge q 57 with hq57 | hq57
              · obtain rfl : q = 56 := by omega
                exact ⟨224, 228, _, by omega, by omega, ok_clos_1_224⟩
              · obtain rfl : q = 57 := by omega
                exact ⟨228, 232, _, by omega, by omega, ok_clos_1_228⟩
            · rcases Nat.lt_or_ge q 59 with hq59 | hq59
              · obtain rfl : q = 58 := by omega
                exact ⟨232, 236, _, by omega, by omega, ok_clos_1_232⟩
              · obtain rfl : q = 59 := by omega
                exact ⟨236, 240, _, by omega, by omega, ok_clos_1_236⟩
          · rcases Nat.lt_or_ge q 62 with hq62 | hq62
            · rcases Nat.lt_or_ge q 61 with hq61 | hq61
              · obtain rfl : q = 60 := by omega
                exact ⟨240, 244, _, by omega, by omega, ok_clos_1_240⟩
              · obtain rfl : q = 61 := by omega
                exact ⟨244, 248, _, by omega, by omega, ok_clos_1_244⟩
            · rcases Nat.lt_or_ge q 63 with hq63 | hq63
              · obtain rfl : q = 62 := by omega
                exact ⟨248, 252, _, by omega, by omega, ok_clos_1_248⟩
              · obtain rfl : q = 63 := by omega
                exact ⟨252, 256, _, by omega, by omega, ok_clos_1_252⟩
  · rcases Nat.lt_or_ge q 96 with hq96 | hq96
    · rcases Nat.lt_or_ge q 80 with hq80 | hq80
      · rcases Nat.lt_or_ge q 72 with hq72 | hq72
        · rcases Nat.lt_or_ge q 68 with hq68 | hq68
          · rcases Nat.lt_or_ge q 66 with hq66 | hq66
            · rcases Nat.lt_or_ge q 65 with hq65 | hq65
              · obtain rfl : q = 64 := by omega
                exact ⟨256, 260, _, by omega, by omega, ok_clos_1_256⟩
              · obtain rfl : q = 65 := by omega
                exact ⟨260, 264, _, by omega, by omega, ok_clos_1_260⟩
            · rcases Nat.lt_or_ge q 67 with hq67 | hq67
              · obtain rfl : q = 66 := by omega
                exact ⟨264, 268, _, by omega, by omega, ok_clos_1_264⟩
              · obtain rfl : q = 67 := by omega
                exact ⟨268, 272, _, by omega, by omega, ok_clos_1_268⟩
          · rcases Nat.lt_or_ge q 70 with hq70 | hq70
            · rcases Nat.lt_or_ge q 69 with hq69 | hq69
              · obtain rfl : q = 68 := by omega
                exact ⟨272, 276, _, by omega, by omega, ok_clos_1_272⟩
              · obtain rfl : q = 69 := by omega
                exact ⟨276, 280, _, by omega, by omega, ok_clos_1_276⟩
            · rcases Nat.lt_or_ge q 71 with hq71 | hq71
              · obtain rfl : q = 70 := by omega
                exact ⟨280, 284, _, by omega, by omega, ok_clos_1_280⟩
              · obtain rfl : q = 71 := by omega
                exact ⟨284, 288, _, by omega, by omega, ok_clos_1_284⟩
        · rcases Nat.lt_or_ge q 76 with hq76 | hq76
          · rcases Nat.lt_or_ge q 74 with hq74 | hq74
            · rcases Nat.lt_or_ge q 73 with hq73 | hq73
              · obtain rfl : q = 72 := by omega
                exact ⟨288, 292, _, by omega, by omega, ok_clos_1_288⟩
              · obtain rfl : q = 73 := by omega
                exact ⟨292, 296, _, by omega, by omega, ok_clos_1_292⟩
            · rcases Nat.lt_or_ge q 75 with hq75 | hq75
              · obtain rfl : q = 74 := by omega
                exact ⟨296, 300, _, by omega, by omega, ok_clos_1_296⟩
              · obtain rfl : q = 75 := by omega
                exact ⟨300, 304, _, by omega, by omega, ok_clos_1_300⟩
          · rcases Nat.lt_or_ge q 78 with hq78 | hq78
            · rcases Nat.lt_or_ge q 77 with hq77 | hq77
              · obtain rfl : q = 76 := by omega
                exact ⟨304, 308, _, by omega, by omega, ok_clos_1_304⟩
              · obtain rfl : q = 77 := by omega
                exact ⟨308, 312, _, by omega, by omega, ok_clos_1_308⟩
            · rcases Nat.lt_or_ge q 79 with hq79 | hq79
              · obtain rfl : q = 78 := by omega
                exact ⟨312, 316, _, by omega, by omega, ok_clos_1_312⟩
              · obtain rfl : q = 79 := by omega
                exact ⟨316, 320, _, by omega, by omega, ok_clos_1_316⟩
      · rcases Nat.lt_or_ge q 88 with hq88 | hq88
        · rcases Nat.lt_or_ge q 84 with hq84 | hq84
          · rcases Nat.lt_or_ge q 82 with hq82 | hq82
            · rcases Nat.lt_or_ge q 81 with hq81 | hq81
              · obtain rfl : q = 80 := by omega
                exact ⟨320, 324, _, by omega, by omega, ok_clos_1_320⟩
              · obtain rfl : q = 81 := by omega
                exact ⟨324, 328, _, by omega, by omega, ok_clos_1_324⟩
            · rcases Nat.lt_or_ge q 83 with hq83 | hq83
              · obtain rfl : q = 82 := by omega
                exact ⟨328, 332, _, by omega, by omega, ok_clos_1_328⟩
              · obtain rfl : q = 83 := by omega
                exact ⟨332, 336, _, by omega, by omega, ok_clos_1_332⟩
          · rcases Nat.lt_or_ge q 86 with hq86 | hq86
            · rcases Nat.lt_or_ge q 85 with hq85 | hq85
              · obtain rfl : q = 84 := by omega
                exact ⟨336, 340, _, by omega, by omega, ok_clos_1_336⟩
              · obtain rfl : q = 85 := by omega
                exact ⟨340, 344, _, by omega, by omega, ok_clos_1_340⟩
            · rcases Nat.lt_or_ge q 87 with hq87 | hq87
              · obtain rfl : q = 86 := by omega
                exact ⟨344, 348, _, by omega, by omega, ok_clos_1_344⟩
              · obtain rfl : q = 87 := by omega
                exact ⟨348, 352, _, by omega, by omega, ok_clos_1_348⟩
        · rcases Nat.lt_or_ge q 92 with hq92 | hq92
          · rcases Nat.lt_or_ge q 90 with hq90 | hq90
            · rcases Nat.lt_or_ge q 89 with hq89 | hq89
              · obtain rfl : q = 88 := by omega
                exact ⟨352, 356, _, by omega, by omega, ok_clos_1_352⟩
              · obtain rfl : q = 89 := by omega
                exact ⟨356, 360, _, by omega, by omega, ok_clos_1_356⟩
            · rcases Nat.lt_or_ge q 91 with hq91 | hq91
              · obtain rfl : q = 90 := by omega
                exact ⟨360, 364, _, by omega, by omega, ok_clos_1_360⟩
              · obtain rfl : q = 91 := by omega
                exact ⟨364, 368, _, by omega, by omega, ok_clos_1_364⟩
          · rcases Nat.lt_or_ge q 94 with hq94 | hq94
            · rcases Nat.lt_or_ge q 93 with hq93 | hq93
              · obtain rfl : q = 92 := by omega
                exact ⟨368, 372, _, by omega, by omega, ok_clos_1_368⟩
              · obtain rfl : q = 93 := by omega
                exact ⟨372, 376, _, by omega, by omega, ok_clos_1_372⟩
            · rcases Nat.lt_or_ge q 95 with hq95 | hq95
              · obtain rfl : q = 94 := by omega
                exact ⟨376, 380, _, by omega, by omega, ok_clos_1_376⟩
              · obtain rfl : q = 95 := by omega
                exact ⟨380, 384, _, by omega, by omega, ok_clos_1_380⟩
    · rcases Nat.lt_or_ge q 112 with hq112 | hq112
      · rcases Nat.lt_or_ge q 104 with hq104 | hq104
        · rcases Nat.lt_or_ge q 100 with hq100 | hq100
          · rcases Nat.lt_or_ge q 98 with hq98 | hq98
            · rcases Nat.lt_or_ge q 97 with hq97 | hq97
              · obtain rfl : q = 96 := by omega
                exact ⟨384, 388, _, by omega, by omega, ok_clos_1_384⟩
              · obtain rfl : q = 97 := by omega
                exact ⟨388, 392, _, by omega, by omega, ok_clos_1_388⟩
            · rcases Nat.lt_or_ge q 99 with hq99 | hq99
              · obtain rfl : q = 98 := by omega
                exact ⟨392, 396, _, by omega, by omega, ok_clos_1_392⟩
              · obtain rfl : q = 99 := by omega
                exact ⟨396, 400, _, by omega, by omega, ok_clos_1_396⟩
          · rcases Nat.lt_or_ge q 102 with hq102 | hq102
            · rcases Nat.lt_or_ge q 101 with hq101 | hq101
              · obtain rfl : q = 100 := by omega
                exact ⟨400, 404, _, by omega, by omega, ok_clos_1_400⟩
              · obtain rfl : q = 101 := by omega
                exact ⟨404, 408, _, by omega, by omega, ok_clos_1_404⟩
            · rcases Nat.lt_or_ge q 103 with hq103 | hq103
              · obtain rfl : q = 102 := by omega
                exact ⟨408, 412, _, by omega, by omega, ok_clos_1_408⟩
              · obtain rfl : q = 103 := by omega
                exact ⟨412, 416, _, by omega, by omega, ok_clos_1_412⟩
        · rcases Nat.lt_or_ge q 108 with hq108 | hq108
          · rcases Nat.lt_or_ge q 106 with hq106 | hq106
            · rcases Nat.lt_or_ge q 105 with hq105 | hq105
              · obtain rfl : q = 104 := by omega
                exact ⟨416, 420, _, by omega, by omega, ok_clos_1_416⟩
              · obtain rfl : q = 105 := by omega
                exact ⟨420, 424, _, by omega, by omega, ok_clos_1_420⟩
            · rcases Nat.lt_or_ge q 107 with hq107 | hq107
              · obtain rfl : q = 106 := by omega
                exact ⟨424, 428, _, by omega, by omega, ok_clos_1_424⟩
              · obtain rfl : q = 107 := by omega
                exact ⟨428, 432, _, by omega, by omega, ok_clos_1_428⟩
          · rcases Nat.lt_or_ge q 110 with hq110 | hq110
            · rcases Nat.lt_or_ge q 109 with hq109 | hq109
              · obtain rfl : q = 108 := by omega
                exact ⟨432, 436, _, by omega, by omega, ok_clos_1_432⟩
              · obtain rfl : q = 109 := by omega
                exact ⟨436, 440, _, by omega, by omega, ok_clos_1_436⟩
            · rcases Nat.lt_or_ge q 111 with hq111 | hq111
              · obtain rfl : q = 110 := by omega
                exact ⟨440, 444, _, by omega, by omega, ok_clos_1_440⟩
              · obtain rfl : q = 111 := by omega
                exact ⟨444, 448, _, by omega, by omega, ok_clos_1_444⟩
      · rcases Nat.lt_or_ge q 120 with hq120 | hq120
        · rcases Nat.lt_or_ge q 116 with hq116 | hq116
          · rcases Nat.lt_or_ge q 114 with hq114 | hq114
            · rcases Nat.lt_or_ge q 113 with hq113 | hq113
              · obtain rfl : q = 112 := by omega
                exact ⟨448, 452, _, by omega, by omega, ok_clos_1_448⟩
              · obtain rfl : q = 113 := by omega
                exact ⟨452, 456, _, by omega, by omega, ok_clos_1_452⟩
            · rcases Nat.lt_or_ge q 115 with hq115 | hq115
              · obtain rfl : q = 114 := by omega
                exact ⟨456, 460, _, by omega, by omega, ok_clos_1_456⟩
              · obtain rfl : q = 115 := by omega
                exact ⟨460, 464, _, by omega, by omega, ok_clos_1_460⟩
          · rcases Nat.lt_or_ge q 118 with hq118 | hq118
            · rcases Nat.lt_or_ge q 117 with hq117 | hq117
              · obtain rfl : q = 116 := by omega
                exact ⟨464, 468, _, by omega, by omega, ok_clos_1_464⟩
              · obtain rfl : q = 117 := by omega
                exact ⟨468, 472, _, by omega, by omega, ok_clos_1_468⟩
            · rcases Nat.lt_or_ge q 119 with hq119 | hq119
              · obtain rfl : q = 118 := by omega
                exact ⟨472, 476, _, by omega, by omega, ok_clos_1_472⟩
              · obtain rfl : q = 119 := by omega
                exact ⟨476, 480, _, by omega, by omega, ok_clos_1_476⟩
        · rcases Nat.lt_or_ge q 124 with hq124 | hq124
          · rcases Nat.lt_or_ge q 122 with hq122 | hq122
            · rcases Nat.lt_or_ge q 121 with hq121 | hq121
              · obtain rfl : q = 120 := by omega
                exact ⟨480, 484, _, by omega, by omega, ok_clos_1_480⟩
              · obtain rfl : q = 121 := by omega
                exact ⟨484, 488, _, by omega, by omega, ok_clos_1_484⟩
            · rcases Nat.lt_or_ge q 123 with hq123 | hq123
              · obtain rfl : q = 122 := by omega
                exact ⟨488, 492, _, by omega, by omega, ok_clos_1_488⟩
              · obtain rfl : q = 123 := by omega
                exact ⟨492, 496, _, by omega, by omega, ok_clos_1_492⟩
          · rcases Nat.lt_or_ge q 126 with hq126 | hq126
            · rcases Nat.lt_or_ge q 125 with hq125 | hq125
              · obtain rfl : q = 124 := by omega
                exact ⟨496, 500, _, by omega, by omega, ok_clos_1_496⟩
              · obtain rfl : q = 125 := by omega
                exact ⟨500, 504, _, by omega, by omega, ok_clos_1_500⟩
            · rcases Nat.lt_or_ge q 127 with hq127 | hq127
              · obtain rfl : q = 126 := by omega
                exact ⟨504, 508, _, by omega, by omega, ok_clos_1_504⟩
              · obtain rfl : q = 127 := by omega
                exact ⟨508, 511, _, by omega, by omega, ok_clos_1_508⟩

theorem clos_dispatch_2 (q : Nat) (hq : q < 128) :
    ∃ lo hi data, lo ≤ 4 * q ∧ min (4 * q + 3) 510 < hi ∧ closChunkOK 2 lo hi data = true := by
  rcases Nat.lt_or_ge q 64 with hq64 | hq64
  · rcases Nat.lt_or_ge q 32 with hq32 | hq32
    · rcases Nat.lt_or_ge q 16 with hq16 | hq16
      · rcases Nat.lt_or_ge q 8 with hq8 | hq8
        · rcases Nat.lt_or_ge q 4 with hq4 | hq4
          · rcases Nat.lt_or_ge q 2 with hq2 | hq2
            · rcases Nat.lt_or_ge q 1 with hq1 | hq1
              · obtain rfl : q = 0 := by omega
                exact ⟨0, 4, _, by omega, by omega, ok_clos_2_0⟩
              · obtain rfl : q = 1 := by omega
                exact ⟨4, 8, _, by omega, by omega, ok_clos_2_4⟩
            · rcases Nat.lt_or_ge q 3 with hq3 | hq3
              · obtain rfl : q = 2 := by omega
                exact ⟨8, 12, _, by omega, by omega, ok_clos_2_8⟩
              · obtain rfl : q = 3 := by omega
                exact ⟨12, 16, _, by omega, by omega, ok_clos_2_12⟩
          · rcases Nat.lt_or_ge q 6 with hq6 | hq6
            · rcases Nat.lt_or_ge q 5 with hq5 | hq5
              · obtain rfl : q = 4 := by omega
                exact ⟨16, 20, _, by omega, by omega, ok_clos_2_16⟩
              · obtain rfl : q = 5 := by omega
                exact ⟨20, 24, _, by omega, by omega, ok_clos_2_20⟩
            · rcases Nat.lt_or_ge q 7 with hq7 | hq7
              · obtain rfl : q = 6 := by omega
                exact ⟨24, 28, _, by omega, by omega, ok_clos_2_24⟩
              · obtain rfl : q = 7 := by omega
                exact ⟨28, 32, _, by omega, by omega, ok_clos_2_28⟩
        · rcases Nat.lt_or_ge q 12 with hq12 | hq12
          · rcases Nat.lt_or_ge q 10 with hq10 | hq10
            · rcases Nat.lt_or_ge q 9 with hq9 | hq9
              · obtain rfl : q = 8 := by omega
                exact ⟨32, 36, _, by omega, by omega, ok_clos_2_32⟩
              · obtain rfl : q = 9 := by omega
                exact ⟨36, 40, _, by omega, by omega, ok_clos_2_36⟩
            · rcases Nat.lt_or_ge q 11 with hq11 | hq11
              · obtain rfl : q = 10 := by omega
                exact ⟨40, 44, _, by omega, by omega, ok_clos_2_40⟩
              · obtain rfl : q = 11 := by omega
                exact ⟨44, 48, _, by omega, by omega, ok_clos_2_44⟩
          · rcases Nat.lt_or_ge q 14 with hq14 | hq14
            · rcases Nat.lt_or_ge q 13 with hq13 | hq13
              · obtain rfl : q = 12 := by omega
                exact ⟨48, 52, _, by omega, by omega, ok_clos_2_48⟩
              · obtain rfl : q = 13 := by omega
                exact ⟨52, 56, _, by omega, by omega, ok_clos_2_52⟩
            · rcases Nat.lt_or_ge q 15 with hq15 | hq15
              · obtain rfl : q = 14 := by omega
                exact ⟨56, 60, _, by omega, by omega, ok_clos_2_56⟩
              · obtain rfl : q = 15 := by omega
                exact ⟨60, 64, _, by omega, by omega, ok_clos_2_60⟩
      · rcases Nat.lt_or_ge q 24 with hq24 | hq24
        · rcases Nat.lt_or_ge q 20 with hq20 | hq20
          · rcases Nat.lt_or_ge q 18 with hq18 | hq18
            · rcases Nat.lt_or_ge q 17 with hq17 | hq17
              · obtain rfl : q = 16 := by omega
                exact ⟨64, 68, _, by omega, by omega, ok_clos_2_64⟩
              · obtain rfl : q = 17 := by omega
                exact ⟨68, 72, _, by omega, by omega, ok_clos_2_68⟩
            · rcases Nat.lt_or_ge q 19 with hq19 | hq19
              · obtain rfl : q = 18 := by omega
                exact ⟨72, 76, _, by omega, by omega, ok_clos_2_72⟩
              · obtain rfl : q = 19 := by omega
                exact ⟨76, 80, _, by omega, by omega, ok_clos_2_76⟩
          · rcases Nat.lt_or_ge q 22 with hq22 | hq22
            · rcases Nat.lt_or_ge q 21 with hq21 | hq21
              · obtain rfl : q = 20 := by omega
                exact ⟨80, 84, _, by omega, by omega, ok_clos_2_80⟩
              · obtain rfl : q = 21 := by omega
                exact ⟨84, 88, _, by omega, by omega, ok_clos_2_84⟩
            · rcases Nat.lt_or_ge q 23 with hq23 | hq23
              · obtain rfl : q = 22 := by omega
                exact ⟨88, 92, _, by omega, by omega, ok_clos_2_88⟩
              · obtain rfl : q = 23 := by omega
                exact ⟨92, 96, _, by omega, by omega, ok_clos_2_92⟩
        · rcases Nat.lt_or_ge q 28 with hq28 | hq28
          · rcases Nat.lt_or_ge q 26 with hq26 | hq26
            · rcases Nat.lt_or_ge q 25 with hq25 | hq25
              · obtain rfl : q = 24 := by omega
                exact ⟨96, 100, _, by omega, by omega, ok_clos_2_96⟩
              · obtain rfl : q = 25 := by omega
                exact ⟨100, 104, _, by omega, by omega, ok_clos_2_100⟩
            · rcases Nat.lt_or_ge q 27 with hq27 | hq27
              · obtain rfl : q = 26 := by omega
                exact ⟨104, 108, _, by omega, by omega, ok_clos_2_104⟩
              · obtain rfl : q = 27 := by omega
                exact ⟨108, 112, _, by omega, by omega, ok_clos_2_108⟩
          · rcases Nat.lt_or_ge q 30 with hq30 | hq30
            · rcases Nat.lt_or_ge q 29 with hq29 | hq29
              · obtain rfl : q = 28 := by omega
                exact ⟨112, 116, _, by omega, by omega, ok_clos_2_112⟩
              · obtain rfl : q = 29 := by omega
                exact ⟨116, 120, _, by omega, by omega, ok_clos_2_116⟩
            · rcases Nat.lt_or_ge q 31 with hq31 | hq31
              · obtain rfl : q = 30 := by omega
                exact ⟨120, 124, _, by omega, by omega, ok_clos_2_120⟩
              · obtain rfl : q = 31 := by omega
                exact ⟨124, 128, _, by omega, by omega, ok_clos_2_124⟩
    · rcases Nat.lt_or_ge q 48 with hq48 | hq48
      · rcases Nat.lt_or_ge q 40 with hq40 | hq40
        · rcases Nat.lt_or_ge q 36 with hq36 | hq36
          · rcases Nat.lt_or_ge q 34 with hq34 | hq34
            · rcases Nat.lt_or_ge q 33 with hq33 | hq33
              · obtain rfl : q = 32 := by omega
                exact ⟨128, 132, _, by omega, by omega, ok_clos_2_128⟩
              · obtain rfl : q = 33 := by omega
                exact ⟨132, 136, _, by omega, by omega, ok_clos_2_132⟩
            · rcases Nat.lt_or_ge q 35 with hq35 | hq35
              · obtain rfl : q = 34 := by omega
                exact ⟨136, 140, _, by omega, by omega, ok_clos_2_136⟩
              · obtain rfl : q = 35 := by omega
                exact ⟨140, 144, _, by omega, by omega, ok_clos_2_140⟩
          · rcases Nat.lt_or_ge q 38 with hq38 | hq38
            · rcases Nat.lt_or_ge q 37 with hq37 | hq37
              · obtain rfl : q = 36 := by omega
                exact ⟨144, 148, _, by omega, by omega, ok_clos_2_144⟩
              · obtain rfl : q = 37 := by omega
                exact ⟨148, 152, _, by omega, by omega, ok_clos_2_148⟩
            · rcases Nat.lt_or_ge q 39 with hq39 | hq39
              · obtain rfl : q = 38 := by omega
                exact ⟨152, 156, _, by omega, by omega, ok_clos_2_152⟩
              · obtain rfl : q = 39 := by omega
                exact ⟨156, 160, _, by omega, by omega, ok_clos_2_156⟩
        · rcases Nat.lt_or_ge q 44 with hq44 | hq44
          · rcases Nat.lt_or_ge q 42 with hq42 | hq42
            · rcases Nat.lt_or_ge q 41 with hq41 | hq41
              · obtain rfl : q = 40 := by omega
                exact ⟨160, 164, _, by omega, by omega, ok_clos_2_160⟩
              · obtain rfl : q = 41 := by omega
                exact ⟨164, 168, _, by omega, by omega, ok_clos_2_164⟩
            · rcases Nat.lt_or_ge q 43 with hq43 | hq43
              · obtain rfl : q = 42 := by omega
                exact ⟨168, 172, _, by omega, by omega, ok_clos_2_168⟩
              · obtain rfl : q = 43 := by omega
                exact ⟨172, 176, _, by omega, by omega, ok_clos_2_172⟩
          · rcases Nat.lt_or_ge q 46 with hq46 | hq46
            · rcases Nat.lt_or_ge q 45 with hq45 | hq45
              · obtain rfl : q = 44 := by omega
                exact ⟨176, 180, _, by omega, by omega, ok_clos_2_176⟩
              · obtain rfl : q = 45 := by omega
                exact ⟨180, 184, _, by omega, by omega, ok_clos_2_180⟩
            · rcases Nat.lt_or_ge q 47 with hq47 | hq47
              · obtain rfl : q = 46 := by omega
                exact ⟨184, 188, _, by omega, by omega, ok_clos_2_184⟩
              · obtain rfl : q = 47 := by omega
                exact ⟨188, 192, _, by omega, by omega, ok_clos_2_188⟩
      · rcases Nat.lt_or_ge q 56 with hq56 | hq56
        · rcases Nat.lt_or_ge q 52 with hq52 | hq52
          · rcases Nat.lt_or_ge q 50 with hq50 | hq50
            · rcases Nat.lt_or_ge q 49 with hq49 | hq49
              · obtain rfl : q = 48 := by omega
                exact ⟨192, 196, _, by omega, by omega, ok_clos_2_192⟩
              · obtain rfl : q = 49 := by omega
                exact ⟨196, 200, _, by omega, by omega, ok_clos_2_196⟩
            · rcases Nat.lt_or_ge q 51 with hq51 | hq51
              · obtain rfl : q = 50 := by omega
                exact ⟨200, 204, _, by omega, by omega, ok_clos_2_200⟩
              · obtain rfl : q = 51 := by omega
                exact ⟨204, 208, _, by omega, by omega, ok_clos_2_204⟩
          · rcases Nat.lt_or_ge q 54 with hq54 | hq54
            · rcases Nat.lt_or_ge q 53 with hq53 | hq53
              · obtain rfl : q = 52 := by omega
                exact ⟨208, 212, _, by omega, by omega, ok_clos_2_208⟩
              · obtain rfl : q = 53 := by omega
                exact ⟨212, 216, _, by omega, by omega, ok_clos_2_212⟩
            · rcases Nat.lt_or_ge q 55 with hq55 | hq55
              · obtain rfl : q = 54 := by omega
                exact ⟨216, 220, _, by omega, by omega, ok_clos_2_216⟩
              · obtain rfl : q = 55 := by omega
                exact ⟨220, 224, _, by omega, by omega, ok_clos_2_220⟩
        · rcases Nat.lt_or_ge q 60 with hq60 | hq60
          · rcases Nat.lt_or_ge q 58 with hq58 | hq58
            · rcases Nat.lt_or_ge q 57 with hq57 | hq57
              · obtain rfl : q = 56 := by omega
                exact ⟨224, 228, _, by omega, by omega, ok_clos_2_224⟩
              · obtain rfl : q = 57 := by omega
                exact ⟨228, 232, _, by omega, by omega, ok_clos_2_228⟩
            · rcases Nat.lt_or_ge q 59 with hq59 | hq59
              · obtain rfl : q = 58 := by omega
                exact ⟨232, 236, _, by omega, by omega, ok_clos_2_232⟩
              · obtain rfl : q = 59 := by omega
                exact ⟨236, 240, _, by omega, by omega, ok_clos_2_236⟩
          · rcases Nat.lt_or_ge q 62 with hq62 | hq62
            · rcases Nat.lt_or_ge q 61 with hq61 | hq61
              · obtain rfl : q = 60 := by omega
                exact ⟨240, 244, _, by omega, by omega, ok_clos_2_240⟩
              · obtain rfl : q = 61 := by omega
                exact ⟨244, 248, _, by omega, by omega, ok_clos_2_244⟩
            · rcases Nat.lt_or_ge q 63 with hq63 | hq63
              · obtain rfl : q = 62 := by omega
                exact ⟨248, 252, _, by omega, by omega, ok_clos_2_248⟩
              · obtain rfl : q = 63 := by omega
                exact ⟨252, 256, _, by omega, by omega, ok_clos_2_252⟩
  · rcases Nat.lt_or_ge q 96 with hq96 | hq96
    · rcases Nat.lt_or_ge q 80 with hq80 | hq80
      · rcases Nat.lt_or_ge q 72 with hq72 | hq72
        · rcases Nat.lt_or_ge q 68 with hq68 | hq68
          · rcases Nat.lt_or_ge q 66 with hq66 | hq66
            · rcases Nat.lt_or_ge q 65 with hq65 | hq65
              · obtain rfl : q = 64 := by omega
                exact ⟨256, 260, _, by omega, by omega, ok_clos_2_256⟩
              · obtain rfl : q = 65 := by omega
                exact ⟨260, 264, _, by omega, by omega, ok_clos_2_260⟩
            · rcases Nat.lt_or_ge q 67 with hq67 | hq67
              · obtain rfl : q = 66 := by omega
                exact ⟨264, 268, _, by omega, by omega, ok_clos_2_264⟩
              · obtain rfl : q = 67 := by omega
                exact ⟨268, 272, _, by omega, by omega, ok_clos_2_268⟩
          · rcases Nat.lt_or_ge q 70 with hq70 | hq70
            · rcases Nat.lt_or_ge q 69 with hq69 | hq69
              · obtain rfl : q = 68 := by omega
                exact ⟨272, 276, _, by omega, by omega, ok_clos_2_272⟩
              · obtain rfl : q = 69 := by omega
                exact ⟨276, 280, _, by omega, by omega, ok_clos_2_276⟩
            · rcases Nat.lt_or_ge q 71 with hq71 | hq71
              · obtain rfl : q = 70 := by omega
                exact ⟨280, 284, _, by omega, by omega, ok_clos_2_280⟩
              · obtain rfl : q = 71 := by omega
                exact ⟨284, 288, _, by omega, by omega, ok_clos_2_284⟩
        · rcases Nat.lt_or_ge q 76 with hq76 | hq76
          · rcases Nat.lt_or_ge q 74 with hq74 | hq74
            · rcases Nat.lt_or_ge q 73 with hq73 | hq73
              · obtain rfl : q = 72 := by omega
                exact ⟨288, 292, _, by omega, by omega, ok_clos_2_288⟩
              · obtain rfl : q = 73 := by omega
                exact ⟨292, 296, _, by omega, by omega, ok_clos_2_292⟩
            · rcases Nat.lt_or_ge q 75 with hq75 | hq75
              · obtain rfl : q = 74 := by omega
                exact ⟨296, 300, _, by omega, by omega, ok_clos_2_296⟩
              · obtain rfl : q = 75 := by omega
                exact ⟨300, 304, _, by omega, by omega, ok_clos_2_300⟩
          · rcases Nat.lt_or_ge q 78 with hq78 | hq78
            · rcases Nat.lt_or_ge q 77 with hq77 | hq77
              · obtain rfl : q = 76 := by omega
                exact ⟨304, 308, _, by omega, by omega, ok_clos_2_304⟩
              · obtain rfl : q = 77 := by omega
                exact ⟨308, 312, _, by omega, by omega, ok_clos_2_308⟩
            · rcases Nat.lt_or_ge q 79 with hq79 | hq79
              · obtain rfl : q = 78 := by omega
                exact ⟨312, 316, _, by omega, by omega, ok_clos_2_312⟩
              · obtain rfl : q = 79 := by omega
                exact ⟨316, 320, _, by omega, by omega, ok_clos_2_316⟩
      · rcases Nat.lt_or_ge q 88 with hq88 | hq88
        · rcases Nat.lt_or_ge q 84 with hq84 | hq84
          · rcases Nat.lt_or_ge q 82 with hq82 | hq82
            · rcases Nat.lt_or_ge q 81 with hq81 | hq81
              · obtain rfl : q = 80 := by omega
                exact ⟨320, 324, _, by omega, by omega, ok_clos_2_320⟩
              · obtain rfl : q = 81 := by omega
                exact ⟨324, 328, _, by omega, by omega, ok_clos_2_324⟩
            · rcases Nat.lt_or_ge q 83 with hq83 | hq83
              · obtain rfl : q = 82 := by omega
                exact ⟨328, 332, _, by omega, by omega, ok_clos_2_328⟩
              · obtain rfl : q = 83 := by omega
                exact ⟨332, 336, _, by omega, by omega, ok_clos_2_332⟩
          · rcases Nat.lt_or_ge q 86 with hq86 | hq86
            · rcases Nat.lt_or_ge q 85 with hq85 | hq85
              · obtain rfl : q = 84 := by omega
                exact ⟨336, 340, _, by omega, by omega, ok_clos_2_336⟩
              · obtain rfl : q = 85 := by omega
                exact ⟨340, 344, _, by omega, by omega, ok_clos_2_340⟩
            · rcases Nat.lt_or_ge q 87 with hq87 | hq87
              · obtain rfl : q = 86 := by omega
                exact ⟨344, 348, _, by omega, by omega, ok_clos_2_344⟩
              · obtain rfl : q = 87 := by omega
                exact ⟨348, 352, _, by omega, by omega, ok_clos_2_348⟩
        · rcases Nat.lt_or_ge q 92 with hq92 | hq92
          · rcases Nat.lt_or_ge q 90 with hq90 | hq90
            · rcases Nat.lt_or_ge q 89 with hq89 | hq89
              · obtain rfl : q = 88 := by omega
                exact ⟨352, 356, _, by omega, by omega, ok_clos_2_352⟩
              · obtain rfl : q = 89 := by omega
                exact ⟨356, 360, _, by omega, by omega, ok_clos_2_356⟩
            · rcases Nat.lt_or_ge q 91 with hq91 | hq91
              · obtain rfl : q = 90 := by omega
                exact ⟨360, 364, _, by omega, by omega, ok_clos_2_360⟩
              · obtain rfl : q = 91 := by omega
                exact ⟨364, 368, _, by omega, by omega, ok_clos_2_364⟩
          · rcases Nat.lt_or_ge q 94 with hq94 | hq94
            · rcases Nat.lt_or_ge q 93 with hq93 | hq93
              · obtain rfl : q = 92 := by omega
                exact ⟨368, 372, _, by omega, by omega, ok_clos_2_368⟩
              · obtain rfl : q = 93 := by omega
                exact ⟨372, 376, _, by omega, by omega, ok_clos_2_372⟩
            · rcases Nat.lt_or_ge q 95 with hq95 | hq95
              · obtain rfl : q = 94 := by omega
                exact ⟨376, 380, _, by omega, by omega, ok_clos_2_376⟩
              · obtain rfl : q = 95 := by omega
                exact ⟨380, 384, _, by omega, by omega, ok_clos_2_380⟩
    · rcases Nat.lt_or_ge q 112 with hq112 | hq112
      · rcases Nat.lt_or_ge q 104 with hq104 | hq104
        · rcases Nat.lt_or_ge q 100 with hq100 | hq100
          · rcases Nat.lt_or_ge q 98 with hq98 | hq98
            · rcases Nat.lt_or_ge q 97 with hq97 | hq97
              · obtain rfl : q = 96 := by omega
                exact ⟨384, 388, _, by omega, by omega, ok_clos_2_384⟩
              · obtain rfl : q = 97 := by omega
                exact ⟨388, 392, _, by omega, by omega, ok_clos_2_388⟩
            · rcases Nat.lt_or_ge q 99 with hq99 | hq99
              · obtain rfl : q = 98 := by omega
                exact ⟨392, 396, _, by omega, by omega, ok_clos_2_392⟩
              · obtain rfl : q = 99 := by omega
                exact ⟨396, 400, _, by omega, by omega, ok_clos_2_396⟩
          · rcases Nat.lt_or_ge q 102 with hq102 | hq102
            · rcases Nat.lt_or_ge q 101 with hq101 | hq101
              · obtain rfl : q = 100 := by omega
                exact ⟨400, 404, _, by omega, by omega, ok_clos_2_400⟩
              · obtain rfl : q = 101 := by omega
                exact ⟨404, 408, _, by omega, by omega, ok_clos_2_404⟩
            · rcases Nat.lt_or_ge q 103 with hq103 | hq103
              · obtain rfl : q = 102 := by omega
                exact ⟨408, 412, _, by omega, by omega, ok_clos_2_408⟩
              · obtain rfl : q = 103 := by omega
                exact ⟨412, 416, _, by omega, by omega, ok_clos_2_412⟩
        · rcases Nat.lt_or_ge q 108 with hq108 | hq108
          · rcases Nat.lt_or_ge q 106 with hq106 | hq106
            · rcases Nat.lt_or_ge q 105 with hq105 | hq105
              · obtain rfl : q = 104 := by omega
                exact ⟨416, 420, _, by omega, by omega, ok_clos_2_416⟩
              · obtain rfl : q = 105 := by omega
                exact ⟨420, 424, _, by omega, by omega, ok_clos_2_420⟩
            · rcases Nat.lt_or_ge q 107 with hq107 | hq107
              · obtain rfl : q = 106 := by omega
                exact ⟨424, 428, _, by omega, by omega, ok_clos_2_424⟩
              · obtain rfl : q = 107 := by omega
                exact ⟨428, 432, _, by omega, by omega, ok_clos_2_428⟩
          · rcases Nat.lt_or_ge q 110 with hq110 | hq110
            · rcases Nat.lt_or_ge q 109 with hq109 | hq109
              · obtain rfl : q = 108 := by omega
                exact ⟨432, 436, _, by omega, by omega, ok_clos_2_432⟩
              · obtain rfl : q = 109 := by omega
                exact ⟨436, 440, _, by omega, by omega, ok_clos_2_436⟩
            · rcases Nat.lt_or_ge q 111 with hq111 | hq111
              · obtain rfl : q = 110 := by omega
                exact ⟨440, 444, _, by omega, by omega, ok_clos_2_440⟩
              · obtain rfl : q = 111 := by omega
                exact ⟨444, 448, _, by omega, by omega, ok_clos_2_444⟩
      · rcases Nat.lt_or_ge q 120 with hq120 | hq120
        · rcases Nat.lt_or_ge q 116 with hq116 | hq116
          · rcases Nat.lt_or_ge q 114 with hq114 | hq114
            · rcases Nat.lt_or_ge q 113 with hq113 | hq113
              · obtain rfl : q = 112 := by omega
                exact ⟨448, 452, _, by omega, by omega, ok_clos_2_448⟩
              · obtain rfl : q = 113 := by omega
                exact ⟨452, 456, _, by omega, by omega, ok_clos_2_452⟩
            · rcases Nat.lt_or_ge q 115 with hq115 | hq115
              · obtain rfl : q = 114 := by omega
                exact ⟨456, 460, _, by omega, by omega, ok_clos_2_456⟩
              · obtain rfl : q = 115 := by omega
                exact ⟨460, 464, _, by omega, by omega, ok_clos_2_460⟩
          · rcases Nat.lt_or_ge q 118 with hq118 | hq118
            · rcases Nat.lt_or_ge q 117 with hq117 | hq117
              · obtain rfl : q = 116 := by omega
                exact ⟨464, 468, _, by omega, by omega, ok_clos_2_464⟩
              · obtain rfl : q = 117 := by omega
                exact ⟨468, 472, _, by omega, by omega, ok_clos_2_468⟩
            · rcases Nat.lt_or_ge q 119 with hq119 | hq119
              · obtain rfl : q = 118 := by omega
                exact ⟨472, 476, _, by omega, by omega, ok_clos_2_472⟩
              · obtain rfl : q = 119 := by omega
                exact ⟨476, 480, _, by omega, by omega, ok_clos_2_476⟩
        · rcases Nat.lt_or_ge q 124 with hq124 | hq124
          · rcases Nat.lt_or_ge q 122 with hq122 | hq122
            · rcases Nat.lt_or_ge q 121 with hq121 | hq121
              · obtain rfl : q = 120 := by omega
                exact ⟨480, 484, _, by omega, by omega, ok_clos_2_480⟩
              · obtain rfl : q = 121 := by omega
                exact ⟨484, 488, _, by omega, by omega, ok_clos_2_484⟩
            · rcases Nat.lt_or_ge q 123 with hq123 | hq123
              · obtain rfl : q = 122 := by omega
                exact ⟨488, 492, _, by omega, by omega, ok_clos_2_488⟩
              · obtain rfl : q = 123 := by omega
                exact ⟨492, 496, _, by omega, by omega, ok_clos_2_492⟩
          · rcases Nat.lt_or_ge q 126 with hq126 | hq126
            · rcases Nat.lt_or_ge q 125 with hq125 | hq125
              · obtain rfl : q = 124 := by omega
                exact ⟨496, 500, _, by omega, by omega, ok_clos_2_496⟩
              · obtain rfl : q = 125 := by omega
                exact ⟨500, 504, _, by omega, by omega, ok_clos_2_500⟩
            · rcases Nat.lt_or_ge q 127 with hq127 | hq127
              · obtain rfl : q = 126 := by omega
                exact ⟨504, 508, _, by omega, by omega, ok_clos_2_504⟩
              · obtain rfl : q = 127 := by omega
                exact ⟨508, 511, _, by omega, by omega, ok_clos_2_508⟩

theorem clos_dispatch (ri j : Nat) (hri : ri < 3) (hj : j < 511) :
    ∃ lo hi data, lo ≤ j ∧ j < hi ∧ closChunkOK ri lo hi data = true := by
  have hq : j / 4 < 128 := by omega
  have key : ∃ lo hi data, lo ≤ 4 * (j / 4) ∧ min (4 * (j / 4) + 3) 510 < hi ∧ closChunkOK ri lo hi data = true := by
    rcases (show ri = 0 ∨ ri = 1 ∨ ri = 2 by omega) with rfl | rfl | rfl
    · exact clos_dispatch_0 _ hq
    · exact clos_dispatch_1 _ hq
    · exact clos_dispatch_2 _ hq
  obtain ⟨lo, hi, data, h1, h2, h3⟩ := key
  exact ⟨lo, hi, data, by omega, by omega, h3⟩

theorem base_dispatch_0 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 0 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_0_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_0_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_0_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_0_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_0_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_0_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_0_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_0_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_0_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_0_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_0_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_0_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_0_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_0_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_0_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_0_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_0_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_0_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_0_18⟩

theorem base_dispatch_1 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 1 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_1_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_1_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_1_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_1_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_1_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_1_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_1_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_1_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_1_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_1_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_1_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_1_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_1_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_1_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_1_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_1_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_1_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_1_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_1_18⟩

theorem base_dispatch_2 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 2 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_2_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_2_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_2_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_2_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_2_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_2_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_2_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_2_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_2_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_2_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_2_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_2_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_2_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_2_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_2_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_2_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_2_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_2_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_2_18⟩

theorem base_dispatch_3 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 3 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_3_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_3_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_3_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_3_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_3_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_3_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_3_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_3_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_3_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_3_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_3_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_3_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_3_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_3_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_3_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_3_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_3_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_3_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_3_18⟩

theorem base_dispatch_4 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 4 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_4_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_4_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_4_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_4_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_4_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_4_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_4_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_4_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_4_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_4_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_4_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_4_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_4_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_4_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_4_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_4_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_4_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_4_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_4_18⟩

theorem base_dispatch_5 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 5 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_5_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_5_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_5_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_5_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_5_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_5_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_5_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_5_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_5_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_5_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_5_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_5_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_5_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_5_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_5_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_5_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_5_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_5_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_5_18⟩

theorem base_dispatch_6 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 6 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_6_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_6_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_6_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_6_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_6_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_6_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_6_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_6_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_6_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_6_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_6_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_6_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_6_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_6_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_6_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_6_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_6_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_6_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_6_18⟩

theorem base_dispatch_7 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 7 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_7_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_7_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_7_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_7_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_7_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_7_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_7_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_7_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_7_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_7_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_7_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_7_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_7_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_7_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_7_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_7_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_7_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_7_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_7_18⟩

theorem base_dispatch_8 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 8 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_8_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_8_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_8_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_8_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_8_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_8_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_8_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_8_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_8_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_8_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_8_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_8_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_8_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_8_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_8_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_8_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_8_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_8_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_8_18⟩

theorem base_dispatch_9 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 9 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_9_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_9_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_9_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_9_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_9_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_9_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_9_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_9_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_9_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_9_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_9_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_9_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_9_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_9_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_9_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_9_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_9_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_9_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_9_18⟩

theorem base_dispatch_10 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 10 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_10_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_10_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_10_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_10_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_10_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_10_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_10_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_10_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_10_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_10_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_10_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_10_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_10_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_10_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_10_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_10_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_10_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_10_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_10_18⟩

theorem base_dispatch_11 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 11 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_11_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_11_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_11_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_11_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_11_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_11_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_11_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_11_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_11_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_11_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_11_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_11_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_11_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_11_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_11_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_11_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_11_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_11_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_11_18⟩

theorem base_dispatch_12 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 12 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_12_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_12_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_12_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_12_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_12_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_12_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_12_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_12_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_12_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_12_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_12_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_12_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_12_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_12_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_12_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_12_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_12_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_12_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_12_18⟩

theorem base_dispatch_13 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 13 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_13_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_13_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_13_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_13_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_13_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_13_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_13_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_13_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_13_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_13_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_13_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_13_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_13_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_13_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_13_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_13_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_13_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_13_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_13_18⟩

theorem base_dispatch_14 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 14 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_14_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_14_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_14_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_14_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_14_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_14_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_14_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_14_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_14_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_14_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_14_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_14_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_14_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_14_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_14_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_14_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_14_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_14_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_14_18⟩

theorem base_dispatch_15 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 15 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_15_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_15_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_15_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_15_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_15_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_15_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_15_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_15_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_15_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_15_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_15_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_15_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_15_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_15_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_15_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_15_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_15_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_15_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_15_18⟩

theorem base_dispatch_16 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 16 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_16_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_16_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_16_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_16_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_16_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_16_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_16_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_16_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_16_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_16_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_16_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_16_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_16_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_16_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_16_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_16_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_16_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_16_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_16_18⟩

theorem base_dispatch_17 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 17 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_17_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_17_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_17_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_17_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_17_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_17_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_17_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_17_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_17_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_17_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_17_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_17_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_17_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_17_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_17_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_17_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_17_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_17_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_17_18⟩

theorem base_dispatch_18 (y : Nat) (hy : y < 19) : ∃ data, baseChunkOK 18 y data = true := by
  rcases Nat.lt_or_ge y 9 with hy9 | hy9
  · rcases Nat.lt_or_ge y 4 with hy4 | hy4
    · rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · rcases Nat.lt_or_ge y 1 with hy1 | hy1
        · obtain rfl : y = 0 := by omega
          exact ⟨_, ok_base_18_0⟩
        · obtain rfl : y = 1 := by omega
          exact ⟨_, ok_base_18_1⟩
      · rcases Nat.lt_or_ge y 3 with hy3 | hy3
        · obtain rfl : y = 2 := by omega
          exact ⟨_, ok_base_18_2⟩
        · obtain rfl : y = 3 := by omega
          exact ⟨_, ok_base_18_3⟩
    · rcases Nat.lt_or_ge y 6 with hy6 | hy6
      · rcases Nat.lt_or_ge y 5 with hy5 | hy5
        · obtain rfl : y = 4 := by omega
          exact ⟨_, ok_base_18_4⟩
        · obtain rfl : y = 5 := by omega
          exact ⟨_, ok_base_18_5⟩
      · rcases Nat.lt_or_ge y 7 with hy7 | hy7
        · obtain rfl : y = 6 := by omega
          exact ⟨_, ok_base_18_6⟩
        · rcases Nat.lt_or_ge y 8 with hy8 | hy8
          · obtain rfl : y = 7 := by omega
            exact ⟨_, ok_base_18_7⟩
          · obtain rfl : y = 8 := by omega
            exact ⟨_, ok_base_18_8⟩
  · rcases Nat.lt_or_ge y 14 with hy14 | hy14
    · rcases Nat.lt_or_ge y 11 with hy11 | hy11
      · rcases Nat.lt_or_ge y 10 with hy10 | hy10
        · obtain rfl : y = 9 := by omega
          exact ⟨_, ok_base_18_9⟩
        · obtain rfl : y = 10 := by omega
          exact ⟨_, ok_base_18_10⟩
      · rcases Nat.lt_or_ge y 12 with hy12 | hy12
        · obtain rfl : y = 11 := by omega
          exact ⟨_, ok_base_18_11⟩
        · rcases Nat.lt_or_ge y 13 with hy13 | hy13
          · obtain rfl : y = 12 := by omega
            exact ⟨_, ok_base_18_12⟩
          · obtain rfl : y = 13 := by omega
            exact ⟨_, ok_base_18_13⟩
    · rcases Nat.lt_or_ge y 16 with hy16 | hy16
      · rcases Nat.lt_or_ge y 15 with hy15 | hy15
        · obtain rfl : y = 14 := by omega
          exact ⟨_, ok_base_18_14⟩
        · obtain rfl : y = 15 := by omega
          exact ⟨_, ok_base_18_15⟩
      · rcases Nat.lt_or_ge y 17 with hy17 | hy17
        · obtain rfl : y = 16 := by omega
          exact ⟨_, ok_base_18_16⟩
        · rcases Nat.lt_or_ge y 18 with hy18 | hy18
          · obtain rfl : y = 17 := by omega
            exact ⟨_, ok_base_18_17⟩
          · obtain rfl : y = 18 := by omega
            exact ⟨_, ok_base_18_18⟩

theorem base_dispatch (x y : Nat) (hx : x < 19) (hy : y < 19) : ∃ data, baseChunkOK x y data = true := by
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact base_dispatch_0 y hy
  · exact base_dispatch_1 y hy
  · exact base_dispatch_2 y hy
  · exact base_dispatch_3 y hy
  · exact base_dispatch_4 y hy
  · exact base_dispatch_5 y hy
  · exact base_dispatch_6 y hy
  · exact base_dispatch_7 y hy
  · exact base_dispatch_8 y hy
  · exact base_dispatch_9 y hy
  · exact base_dispatch_10 y hy
  · exact base_dispatch_11 y hy
  · exact base_dispatch_12 y hy
  · exact base_dispatch_13 y hy
  · exact base_dispatch_14 y hy
  · exact base_dispatch_15 y hy
  · exact base_dispatch_16 y hy
  · exact base_dispatch_17 y hy
  · exact base_dispatch_18 y hy

end KeranenAdditive.Kern
