module

public import ArithmeticJets.FueterDyadic

/-!
# Short determinant certificates for prime exponent boxes

A small rational witness for a truncated power congruence forces the determinant
of the witness and the odd endpoints to vanish. The witness numerator is too
large to divide a nonzero endpoint in the box.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- An odd primitive ratio whose cross differences in the q-box are below the modulus. -/
def boxCert (q k u v : ℕ) : Bool :=
  k.ble q && q.blt u && (u % 2 == 1) && (v % 2 == 1) && (Nat.gcd u v == 1) &&
    (q * (u + v)).blt (2 ^ k) && (u ^ q % (2 ^ k) == 3 * v ^ q % (2 ^ k))

theorem boxCert_sound {q k u v : ℕ} (h : boxCert q k u v = true) :
    k ≤ q ∧ q < u ∧ Odd (u : ℤ) ∧ Odd (v : ℤ) ∧ Nat.Coprime u v ∧
      q * (u + v) < 2 ^ k ∧ (2 : ℤ) ^ k ∣ (u : ℤ) ^ q - 3 * (v : ℤ) ^ q := by
  simp only [boxCert, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq, and_assoc] at h
  obtain ⟨hk, hq, hu, hv, hg, hb, he⟩ := h
  refine ⟨hk, hq, ?_, ?_, hg, hb, ?_⟩
  · rw [Int.odd_iff]
    exact_mod_cast hu
  · rw [Int.odd_iff]
    exact_mod_cast hv
  · have hm : u ^ q ≡ 3 * v ^ q [MOD 2 ^ k] := he
    exact_mod_cast hm.symm.dvd

/-- Each row contains the modulus exponent, numerator and denominator for one
odd exponent. An empty list covers an empty interval. -/
def boxRows (q : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, u, v) :: rows => boxCert q k u v && boxRows (q + 2) rows

theorem boxRows_sound {rows : List (ℕ × ℕ × ℕ)} {n q : ℕ}
    (h : boxRows n rows = true) (hn : Odd n) (ho : Odd q)
    (hle : n ≤ q) (hlt : q < n + 2 * rows.length) :
    ∃ k u v, boxCert q k u v = true := by
  induction rows generalizing n with
  | nil => simp at hlt; omega
  | cons row rows ih =>
    obtain ⟨k, u, v⟩ := row
    rw [boxRows, Bool.and_eq_true] at h
    by_cases he : n = q
    · exact ⟨k, u, v, he ▸ h.1⟩
    rw [List.length_cons] at hlt
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := ho
    exact ih h.2 ⟨i + 1, by omega⟩ (by omega) (by omega)

/-- A determinant smaller than its modulus must vanish. A reduced ratio with numerator
above the box bound cannot then have a representative with odd numerator in the box. -/
theorem short_determinant_impossible {q k u v : ℕ} (hsize : q * (u + v) < 2 ^ k)
    (hu : q < u) (hcop : Nat.Coprime u v) {r s : ℤ} (hr : Odd r)
    (hrb : |r| ≤ (q : ℤ)) (hsb : |s| ≤ (q : ℤ))
    (hd : (2 : ℤ) ^ k ∣ r * (v : ℤ) - (u : ℤ) * s) : False := by
  have hlt : |r * (v : ℤ) - (u : ℤ) * s| < 2 ^ k := by
    have hsize' : (q : ℤ) * (u + (v : ℤ)) < 2 ^ k := by exact_mod_cast hsize
    refine lt_of_le_of_lt ((abs_sub _ _).trans ?_) hsize'
    rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg v),
      abs_of_nonneg (Int.natCast_nonneg u), mul_add, add_comm ((q : ℤ) * u),
      mul_comm (q : ℤ) (u : ℤ)]
    exact add_le_add (mul_le_mul_of_nonneg_right hrb (Int.natCast_nonneg v))
      (mul_le_mul_of_nonneg_left hsb (Int.natCast_nonneg u))
  have he : r * (v : ℤ) = (u : ℤ) * s := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
    exact hlt.trans_le (le_abs_self _)
  have he' := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at he'
  have hur : u ∣ r.natAbs := hcop.dvd_of_dvd_mul_right (show u ∣ r.natAbs * v by
    rw [he']
    exact dvd_mul_right _ _)
  have hr₀ : r ≠ 0 := by rw [Int.odd_iff] at hr; omega
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hr₀) hur
  rw [← Int.natCast_natAbs] at hrb
  omega

/-- A single valid row excludes all nontrivial collisions in the prime box. -/
theorem separates_box_of_cert {q k u v : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hw : boxCert q k u v = true) {a b c d : ℤ}
    (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q) (hb : size a b c d ≤ (q : ℤ)) :
    (a, b) = (c, d) := by
  by_contra hne
  obtain ⟨r, s, x, y, hr, hs, _, _, hmax, hc, _, hd⟩ :=
    small_height_dyadic hq hq5 hne he hb
  obtain ⟨hk, hu, hou, hov, hcop, hsize, huv⟩ := boxCert_sound hw
  have hrs := (pow_dvd_pow (2 : ℤ) hk).trans hd
  have hdet := short_odd_ratio_dvd (hq.odd_of_ne_two (by omega)) hr hs hou hov hrs huv
  exact short_determinant_impossible hsize hu hcop hr ((le_max_left _ _).trans hmax)
    (by omega) hdet

/-- At seven the signed witness −9/5 excludes every possible odd endpoint pair. -/
theorem separates_box_seven {a b c d : ℤ} (he : a ^ 7 + 3 * b ^ 7 = c ^ 7 + 3 * d ^ 7)
    (hb : size a b c d ≤ 7) : (a, b) = (c, d) := by
  by_contra hne
  obtain ⟨r, s, u, v, hr, hs, _, _, h, hm, _, hmod⟩ :=
    small_height_dyadic Nat.prime_seven (by norm_num) hne he (by simpa using hb)
  have hd := odd_ratio_dvd (show Odd 7 from ⟨3, rfl⟩) hr hs
    (show Odd (-9 : ℤ) from ⟨-5, rfl⟩) (show Odd (5 : ℤ) from ⟨2, rfl⟩)
    hmod ⟨-39198, by norm_num⟩
  norm_num only [Nat.cast_ofNat] at h
  norm_num at hd
  have hrb : -7 ≤ r ∧ r ≤ 7 := abs_le.mp ((le_max_left _ _).trans h)
  have hsb : -6 ≤ s ∧ s ≤ 6 := abs_le.mp ((le_max_left _ |v|).trans (by omega))
  have heq : r * 5 = -9 * s := by omega
  have hr9 : 9 ∣ r := ⟨-2 * s - r, by omega⟩
  rw [Int.odd_iff] at hr
  omega

/-- Certificates for the odd exponents from 13 through 999, in increasing order. -/
def boxWitnesses : List (ℕ × ℕ × ℕ) :=
  [(10, 31, 37), (10, 25, 11), (11, 91, 9), (11, 47, 29), (10, 29, 15), (12, 49, 51),
    (11, 31, 21), (16, 1259, 49), (12, 37, 71), (12, 57, 43), (13, 203, 25), (13, 97, 83),
    (13, 129, 91), (14, 129, 227), (14, 177, 155), (12, 55, 21), (12, 63, 5), (16, 853, 63),
    (12, 73, 3), (14, 173, 55), (14, 133, 135), (13, 81, 19), (13, 101, 23), (15, 317, 71),
    (15, 219, 313), (13, 89, 11), (15, 427, 57), (19, 4457, 107), (16, 569, 67), (15, 255, 29),
    (14, 89, 83), (14, 103, 37), (19, 4609, 59), (15, 221, 87), (15, 257, 107), (15, 223, 45),
    (21, 24541, 79), (15, 89, 171), (15, 355, 1), (16, 461, 119), (15, 193, 59), (16, 395, 33),
    (15, 103, 77), (16, 463, 61), (15, 151, 45), (16, 203, 129), (16, 201, 163), (15, 125, 71),
    (16, 257, 187), (17, 207, 557), (15, 153, 115), (19, 2599, 5), (17, 545, 251),
    (16, 269, 199), (16, 151, 189), (20, 4429, 119), (16, 431, 21), (15, 185, 43),
    (17, 875, 121), (17, 649, 203), (16, 175, 309), (17, 683, 161), (16, 279, 125),
    (18, 1759, 13), (17, 223, 613), (17, 467, 185), (16, 221, 95), (17, 367, 477),
    (18, 791, 109), (18, 1365, 31), (17, 577, 11), (17, 463, 29), (16, 223, 165), (17, 271, 429),
    (20, 4527, 101), (17, 303, 349), (17, 711, 61), (16, 257, 99), (16, 259, 33),
    (18, 1173, 271), (18, 1037, 383), (17, 199, 277), (24, 61187, 193), (18, 1061, 287),
    (17, 413, 15), (17, 393, 187), (19, 1975, 29), (18, 1217, 19), (18, 551, 701),
    (17, 479, 157), (16, 313, 19), (18, 753, 131), (19, 1319, 221), (18, 525, 391),
    (20, 4425, 163), (17, 275, 233), (18, 661, 87), (19, 715, 673), (18, 221, 863),
    (20, 4129, 211), (18, 973, 159), (18, 557, 167), (19, 545, 1451), (26, 299537, 131),
    (23, 36041, 531), (17, 283, 209), (17, 355, 161), (18, 1015, 53), (19, 1145, 643),
    (17, 343, 165), (17, 331, 57), (18, 597, 335), (18, 725, 151), (19, 1797, 79),
    (17, 247, 189), (18, 465, 611), (19, 817, 939), (18, 289, 387), (18, 463, 549),
    (19, 1317, 383), (20, 1705, 2099), (17, 377, 107), (19, 533, 519), (19, 1055, 173),
    (18, 289, 443), (21, 4307, 25), (19, 1393, 347), (18, 419, 153), (18, 665, 67),
    (18, 629, 31), (18, 523, 153), (19, 829, 359), (18, 601, 99), (18, 433, 179),
    (20, 2887, 205), (19, 707, 313), (21, 6079, 69), (18, 409, 75), (19, 1471, 277),
    (19, 1249, 467), (18, 657, 11), (18, 475, 177), (18, 305, 539), (21, 3453, 71),
    (21, 5371, 345), (20, 2469, 815), (19, 527, 709), (19, 351, 1325), (20, 2691, 337),
    (18, 451, 169), (21, 3407, 421), (19, 607, 333), (20, 937, 1587), (18, 643, 137),
    (17, 367, 37), (19, 1397, 207), (18, 435, 161), (19, 343, 549), (20, 1643, 25),
    (19, 709, 543), (18, 465, 299), (20, 1603, 265), (23, 13191, 109), (20, 1791, 1165),
    (20, 1117, 1487), (19, 877, 615), (19, 671, 149), (20, 1133, 1623), (20, 1547, 457),
    (19, 471, 773), (19, 691, 785), (20, 2457, 379), (20, 1249, 379), (19, 959, 221),
    (20, 1691, 1193), (19, 829, 135), (19, 1313, 27), (19, 681, 571), (21, 1075, 2769),
    (19, 449, 307), (21, 4389, 103), (20, 1931, 1), (18, 479, 213), (19, 539, 577),
    (19, 651, 457), (20, 2231, 37), (19, 405, 647), (21, 4569, 443), (19, 1033, 51),
    (23, 15047, 373), (20, 1363, 1297), (19, 459, 401), (20, 1241, 771), (21, 1679, 1005),
    (21, 2653, 1247), (23, 14551, 405), (21, 3209, 371), (21, 1095, 1589), (22, 7507, 81),
    (20, 1591, 469), (20, 709, 1319), (23, 10715, 529), (19, 703, 533), (20, 2027, 209),
    (20, 2157, 319), (21, 2777, 747), (20, 1357, 335), (18, 465, 131), (20, 1087, 517),
    (19, 463, 557), (21, 457, 2691), (20, 935, 389), (19, 575, 549), (21, 3015, 1333),
    (23, 11341, 783), (25, 59055, 317), (22, 5129, 595), (20, 1457, 531), (23, 16131, 1),
    (20, 1807, 381), (21, 4101, 455), (20, 1351, 501), (23, 10517, 103), (21, 3383, 405),
    (20, 1233, 43), (26, 139253, 415), (20, 1565, 287), (21, 2187, 113), (19, 523, 297),
    (21, 1561, 1003), (20, 741, 791), (23, 11419, 321), (20, 1227, 521), (20, 1087, 61),
    (19, 783, 133), (21, 3389, 295), (20, 997, 999), (19, 663, 101), (21, 3423, 277),
    (21, 1793, 531), (21, 3377, 459), (21, 2057, 2139), (21, 2055, 109), (19, 745, 43),
    (22, 3869, 911), (20, 629, 1023), (20, 1763, 257), (21, 3593, 363), (22, 4891, 249),
    (19, 761, 235), (21, 1813, 1287), (24, 21669, 95), (22, 7259, 345), (22, 651, 4673),
    (20, 1313, 491), (20, 761, 251), (21, 3133, 271), (20, 1359, 557), (20, 797, 799),
    (20, 1109, 815), (21, 1367, 813), (22, 5627, 465), (20, 1053, 383), (20, 1531, 97),
    (21, 959, 2117), (20, 611, 425), (20, 1823, 53), (21, 1041, 1123), (20, 1533, 367),
    (21, 2175, 541), (27, 172739, 353), (21, 1695, 461), (21, 1541, 935), (21, 2369, 259),
    (20, 1267, 529), (21, 2561, 755), (20, 1179, 473), (21, 1753, 1195), (21, 1471, 1653),
    (21, 3001, 123), (21, 1603, 561), (20, 1277, 503), (20, 1133, 463), (21, 1535, 1357),
    (21, 1535, 933), (20, 1195, 417), (22, 4143, 389), (20, 683, 305), (21, 3293, 239),
    (20, 697, 747), (19, 725, 7), (20, 1523, 41), (22, 3789, 2975), (21, 1711, 365),
    (20, 1313, 171), (21, 1487, 797), (20, 1385, 243), (24, 19573, 479), (23, 11801, 1843),
    (21, 2161, 643), (21, 839, 1213), (22, 3755, 1569), (22, 3445, 1031), (20, 623, 829),
    (21, 1351, 1501), (20, 1151, 317), (22, 1893, 1463), (21, 1787, 321), (21, 1493, 759),
    (22, 4487, 373), (21, 2047, 53), (23, 9237, 847), (21, 2167, 557), (22, 3179, 1857),
    (23, 12217, 147), (21, 2061, 23), (22, 5193, 755), (21, 1851, 1105), (22, 3601, 2619),
    (20, 923, 1), (20, 1061, 391), (21, 1501, 599), (22, 1751, 4061), (28, 213107, 1193),
    (22, 1649, 4331), (23, 971, 5953), (20, 837, 55), (22, 3729, 1795), (21, 2067, 161),
    (22, 2263, 3333), (21, 1819, 393), (20, 821, 655), (22, 3713, 91), (21, 2439, 565),
    (22, 4915, 49), (21, 2311, 389), (26, 66149, 967), (22, 4749, 487), (21, 2285, 143),
    (22, 2963, 649), (21, 1485, 287), (22, 4675, 41), (23, 6273, 5195), (22, 3477, 719),
    (22, 3547, 569), (22, 3027, 2681), (23, 7603, 913), (20, 993, 83), (22, 5079, 365),
    (22, 2611, 825), (22, 2637, 1487), (22, 3065, 251), (22, 1723, 3353), (21, 1781, 671),
    (21, 1239, 733), (22, 3273, 2123), (22, 4419, 17), (21, 1207, 645), (20, 955, 457),
    (26, 76233, 299), (23, 11097, 323), (23, 7249, 1395), (22, 4133, 311), (22, 2457, 2939),
    (26, 73275, 377), (23, 7819, 961), (27, 115577, 1075), (23, 3859, 6505), (21, 1585, 203),
    (22, 2581, 1407), (21, 1835, 633), (21, 1521, 1219), (22, 3219, 1025), (23, 9489, 851),
    (21, 1417, 163), (22, 2743, 2261), (22, 1637, 2951), (22, 2041, 3051), (22, 3577, 851),
    (22, 2457, 1787), (21, 1569, 187), (21, 933, 1615), (21, 1839, 389), (21, 2161, 227),
    (21, 1963, 361), (22, 2619, 497), (22, 3259, 41), (20, 867, 121), (22, 2063, 2197),
    (22, 2945, 2083), (21, 879, 1157), (21, 1493, 15), (22, 2095, 1557), (22, 3271, 725),
    (22, 3237, 1463), (22, 3389, 39), (22, 2517, 1847), (23, 6361, 1771), (25, 38135, 413),
    (21, 1841, 163), (21, 1981, 271), (21, 1333, 479), (20, 997, 55), (22, 3439, 93),
    (22, 2655, 901), (22, 1313, 3203), (22, 2391, 1021), (22, 2555, 737), (21, 1027, 369),
    (29, 601111, 325), (21, 863, 885), (25, 26401, 1043), (22, 1825, 699), (21, 1383, 1109),
    (21, 1691, 553), (21, 2311, 5), (22, 3551, 1125), (23, 5231, 1165), (23, 8223, 1013),
    (22, 2487, 1333), (22, 3159, 1325), (24, 10627, 617), (23, 2669, 6639), (22, 2453, 591),
    (22, 3491, 977), (23, 5531, 81), (22, 995, 3617), (22, 1861, 703), (23, 7467, 713),
    (25, 21483, 481), (22, 3521, 843), (22, 1749, 1231), (23, 5893, 3495), (21, 1317, 175),
    (22, 3617, 75), (22, 2031, 2269), (22, 1553, 1867), (25, 34931, 1977), (29, 397245, 479),
    (23, 5153, 307), (23, 3695, 3157), (23, 3439, 1613), (22, 1679, 1413), (22, 2833, 995),
    (22, 3309, 1343), (21, 1059, 521), (23, 4557, 335), (24, 8777, 1515), (22, 2637, 191),
    (21, 1795, 73), (22, 971, 3545), (22, 2093, 1847), (24, 12535, 781), (22, 3169, 1219),
    (25, 29557, 6727), (22, 1417, 1387), (22, 1921, 2427), (24, 11939, 1129), (22, 3027, 113),
    (28, 282761, 587), (23, 2749, 5039), (22, 3959, 517), (22, 3983, 37), (22, 3211, 81),
    (21, 1121, 731), (23, 3221, 5631), (21, 1459, 81), (24, 10201, 251), (22, 3151, 469),
    (23, 7121, 1171), (27, 89701, 1047), (22, 1753, 1499), (22, 2455, 397), (22, 1171, 2233),
    (24, 11737, 755), (22, 1329, 1859), (23, 2399, 3269), (22, 2921, 539), (23, 7135, 21),
    (22, 1855, 1069), (22, 991, 2149), (25, 27387, 6961), (28, 261411, 673), (22, 3263, 973),
    (24, 8793, 1379), (23, 5695, 29), (22, 1463, 669), (23, 5801, 2507), (22, 1703, 2237),
    (23, 7143, 821), (24, 5809, 2747), (22, 3081, 971), (23, 4709, 871), (23, 3773, 2839)]

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4096 in
theorem small_box_witness {q : ℕ} (ho : Odd q) (hl : 13 ≤ q) (hu : q ≤ 1000) :
    ∃ k u v, boxCert q k u v = true := by
  have hc : boxRows 13 boxWitnesses = true := by rfl
  have he : boxWitnesses.length = 494 := by rfl
  apply boxRows_sound hc (by exact ⟨6, rfl⟩) ho hl
  rw [he]
  omega

/-- Injectivity on the full signed box of radius q at every prime in [5, 1000]. -/
theorem separates_box_thousand {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hq' : q ≤ 1000)
    {a b c d : ℤ} (he : a ^ q + 3 * b ^ q = c ^ q + 3 * d ^ q)
    (hb : size a b c d ≤ (q : ℤ)) : (a, b) = (c, d) := by
  have ho := hq.odd_of_ne_two (by omega)
  by_cases hl : 13 ≤ q
  · obtain ⟨k, u, v, hw⟩ := small_box_witness ho hl hq'
    exact separates_box_of_cert hq hq5 hw he hb
  have h9 : q ≠ 9 := by
    rintro rfl
    have := (Nat.dvd_prime hq).mp (show 3 ∣ 9 by norm_num)
    omega
  obtain ⟨i, hi⟩ := ho
  rcases (show q = 5 ∨ q = 7 ∨ q = 11 by omega) with rfl | rfl | rfl
  · exact separates_box_five he (by simpa using hb)
  · exact separates_box_seven he (by simpa using hb)
  · exact separates_box_eleven he (by simpa using hb)

end ArithmeticJets.FueterPolya
