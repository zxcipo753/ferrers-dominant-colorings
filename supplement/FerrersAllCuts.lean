import FerrersCutCore

/- Each branch supplies two covers from the paper. Only arithmetic and the
general row/column cover inequality in RankData enter the verification. -/
namespace FerrersCuts
set_option maxHeartbeats 2000000
theorem cut_AAA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .A .A a b c u v w (q i) ≤ budget .A .A .A a b c u v w := by
  by_cases h1 : 0 ≤ -b + v
  ·
    apply byCovers d .A .A .A (0) ⟨0, 0, 0, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    apply byCovers d .A .A .A (0) ⟨0, 0, 0, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_AAP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .A .P a b c u v w (q i) ≤ budget .A .A .P a b c u v w := by
  by_cases h2 : 0 ≤ -b + v
  ·
    by_cases h3 : 0 ≤ c - u
    ·
      apply byCovers d .A .A .P (a) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .A .A .P (a) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, 0, u, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    by_cases h4 : 0 ≤ c - u
    ·
      apply byCovers d .A .A .P (a) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, 0, c, 0, v, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .A .A .P (a) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, 0, 0, u, v, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_AAB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .A .B a b c u v w (q i) ≤ budget .A .A .B a b c u v w := by
  by_cases h5 : 0 ≤ -b + v
  ·
    apply byCovers d .A .A .B (a) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    apply byCovers d .A .A .B (a) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_APA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .P .A a b c u v w (q i) ≤ budget .A .P .A a b c u v w := by
  by_cases h6 : 0 ≤ -b + v
  ·
    by_cases h7 : 0 ≤ -a - b + v
    ·
      apply byCovers d .A .P .A (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, 0, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .A .P .A (0) ⟨0, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    apply byCovers d .A .P .A (0) ⟨0, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_APP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .P .P a b c u v w (q i) ≤ budget .A .P .P a b c u v w := by
  by_cases h8 : 0 ≤ -b + v
  ·
    by_cases h9 : 0 ≤ -a + v
    ·
      by_cases h10 : 0 ≤ c - u
      ·
        apply byCovers d .A .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        by_cases h11 : 0 ≤ -a - b + v
        ·
          apply byCovers d .A .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
        ·
          apply byCovers d .A .P .P (0) ⟨0, 0, c, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      by_cases h12 : 0 ≤ c - u
      ·
        apply byCovers d .A .P .P (a - v) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
      ·
        apply byCovers d .A .P .P (a - v) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
  ·
    by_cases h13 : 0 ≤ -a + v
    ·
      by_cases h14 : 0 ≤ c - u
      ·
        apply byCovers d .A .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, 0, c, 0, v, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        apply byCovers d .A .P .P (0) ⟨0, 0, c, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      by_cases h15 : 0 ≤ c - u
      ·
        apply byCovers d .A .P .P (a - v) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, 0, c, 0, v, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
      ·
        apply byCovers d .A .P .P (a - v) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]

theorem cut_APB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .P .B a b c u v w (q i) ≤ budget .A .P .B a b c u v w := by
  by_cases h16 : 0 ≤ -b + v
  ·
    by_cases h17 : 0 ≤ -a + v
    ·
      apply byCovers d .A .P .B (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .A .P .B (a - v) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
  ·
    by_cases h18 : 0 ≤ -a + v
    ·
      apply byCovers d .A .P .B (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .A .P .B (a - v) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]

theorem cut_ABA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .B .A a b c u v w (q i) ≤ budget .A .B .A a b c u v w := by
  by_cases h19 : 0 ≤ -b + v
  ·
    by_cases h20 : 0 ≤ -a - b + v + w
    ·
      apply byCovers d .A .B .A (0) ⟨a, b, 0, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .A .B .A (0) ⟨0, 0, 0, 0, v, w⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    by_cases h21 : 0 ≤ -a + w
    ·
      apply byCovers d .A .B .A (0) ⟨a, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .A .B .A (0) ⟨0, 0, 0, 0, v, w⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_ABP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .B .P a b c u v w (q i) ≤ budget .A .B .P a b c u v w := by
  by_cases h22 : 0 ≤ -b + v
  ·
    by_cases h23 : 0 ≤ -a + v + w
    ·
      by_cases h24 : 0 ≤ -a - b + v + w
      ·
        apply byCovers d .A .B .P (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        apply byCovers d .A .B .P (0) ⟨0, 0, c, 0, v, w⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .A .B .P (a - v - w) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
  ·
    by_cases h25 : 0 ≤ -a + v + w
    ·
      by_cases h26 : 0 ≤ -a + w
      ·
        apply byCovers d .A .B .P (0) ⟨a, 0, c, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        apply byCovers d .A .B .P (0) ⟨0, 0, c, 0, v, w⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .A .B .P (a - v - w) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]

theorem cut_ABB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .A .B .B a b c u v w (q i) ≤ budget .A .B .B a b c u v w := by
  by_cases h27 : 0 ≤ -b + v
  ·
    by_cases h28 : 0 ≤ a - v - w
    ·
      apply byCovers d .A .B .B (a - v - w) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      apply byCovers d .A .B .B (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
  ·
    by_cases h29 : 0 ≤ a - v - w
    ·
      apply byCovers d .A .B .B (a - v - w) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      apply byCovers d .A .B .B (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]

theorem cut_PAA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .A .A a b c u v w (q i) ≤ budget .P .A .A a b c u v w := by
  by_cases h30 : 0 ≤ a - w
  ·
    by_cases h31 : 0 ≤ -b + v
    ·
      by_cases h32 : 0 ≤ a - u - w
      ·
        apply byCovers d .P .A .A (0) ⟨0, 0, 0, u, 0, 0⟩ ⟨a, b, 0, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
      ·
        apply byCovers d .P .A .A (0) ⟨a - w, 0, 0, 0, 0, 0⟩ ⟨0, b, 0, u, 0, w⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .P .A .A (0) ⟨a - w, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, u, v, w⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ v by omega)]
  ·
    by_cases h33 : 0 ≤ -b + v
    ·
      apply byCovers d .P .A .A (0) ⟨0, 0, 0, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .P .A .A (0) ⟨0, 0, 0, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_PAP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .A .P a b c u v w (q i) ≤ budget .P .A .P a b c u v w := by
  by_cases h34 : 0 ≤ a - w
  ·
    by_cases h35 : 0 ≤ -b + v
    ·
      by_cases h36 : 0 ≤ a + c - u - w
      ·
        apply byCovers d .P .A .P (w) ⟨0, 0, 0, u, 0, w⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        apply byCovers d .P .A .P (w) ⟨a, 0, c, 0, 0, 0⟩ ⟨0, b, 0, u, 0, w⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .P .A .P (w) ⟨a, 0, c, 0, 0, 0⟩ ⟨0, 0, 0, u, v, w⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ v by omega)]
  ·
    by_cases h37 : 0 ≤ -b + v
    ·
      by_cases h38 : 0 ≤ c - u
      ·
        apply byCovers d .P .A .P (a) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        apply byCovers d .P .A .P (a) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, 0, u, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      by_cases h39 : 0 ≤ c - u
      ·
        apply byCovers d .P .A .P (a) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, 0, c, 0, v, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
      ·
        apply byCovers d .P .A .P (a) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, 0, 0, u, v, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_PAB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .A .B a b c u v w (q i) ≤ budget .P .A .B a b c u v w := by
  by_cases h40 : 0 ≤ a - w
  ·
    by_cases h41 : 0 ≤ -b + v
    ·
      apply byCovers d .P .A .B (w) ⟨0, 0, 0, u, 0, w⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .P .A .B (w) ⟨0, 0, 0, u, 0, w⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    by_cases h42 : 0 ≤ -b + v
    ·
      apply byCovers d .P .A .B (a) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .P .A .B (a) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_PPA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .P .A a b c u v w (q i) ≤ budget .P .P .A a b c u v w := by
  by_cases h43 : 0 ≤ a - w
  ·
    by_cases h44 : 0 ≤ -b + v
    ·
      by_cases h45 : 0 ≤ a - u - w
      ·
        apply byCovers d .P .P .A (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, 0, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
      ·
        by_cases h46 : 0 ≤ -b + v - w
        ·
          apply byCovers d .P .P .A (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, 0, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a + u + w by omega)]
        ·
          by_cases h47 : 0 ≤ v - w
          ·
            apply byCovers d .P .P .A (0) ⟨a, v - w, 0, 0, 0, 0⟩ ⟨0, 0, 0, u, v, b - v + w⟩
            · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
            · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
            · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
            · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ -b + v by omega) (show (0:ℤ) ≤ -a + u + w by omega), mul_nonneg (show (0:ℤ) ≤ -b + v by omega) (show (0:ℤ) ≤ v - w by omega)]
          ·
            apply byCovers d .P .P .A (0) ⟨a + v - w, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, u, v, b - v + w⟩
            · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
            · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
            · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
            · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ b by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      apply byCovers d .P .P .A (0) ⟨a - w, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ w by omega)]
  ·
    by_cases h48 : 0 ≤ -b + v
    ·
      by_cases h49 : 0 ≤ -a - b + v
      ·
        apply byCovers d .P .P .A (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, 0, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        apply byCovers d .P .P .A (0) ⟨0, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .P .P .A (0) ⟨0, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_PPP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .P .P a b c u v w (q i) ≤ budget .P .P .P a b c u v w := by
  by_cases h50 : 0 ≤ a - w
  ·
    by_cases h51 : 0 ≤ -b + v
    ·
      by_cases h52 : 0 ≤ v - w
      ·
        by_cases h53 : 0 ≤ a + c - u - w
        ·
          apply byCovers d .P .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
        ·
          apply byCovers d .P .P .P (0) ⟨a, 0, c, 0, v - w, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ u by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -b + v by omega)]
      ·
        by_cases h54 : 0 ≤ a + c - u - w
        ·
          apply byCovers d .P .P .P (-v + w) ⟨0, 0, 0, u, 0, w⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
        ·
          apply byCovers d .P .P .P (-v + w) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ u by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -b + v by omega)]
    ·
      by_cases h55 : 0 ≤ v - w
      ·
        apply byCovers d .P .P .P (0) ⟨a, 0, c, 0, v - w, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
      ·
        apply byCovers d .P .P .P (-v + w) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
  ·
    by_cases h56 : 0 ≤ -b + v
    ·
      by_cases h57 : 0 ≤ -a + v
      ·
        by_cases h58 : 0 ≤ c - u
        ·
          apply byCovers d .P .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
        ·
          by_cases h59 : 0 ≤ -a - b + v
          ·
            apply byCovers d .P .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
            · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
            · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
            · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
            · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
          ·
            apply byCovers d .P .P .P (0) ⟨0, 0, c, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
            · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
            · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
            · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
            · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
      ·
        by_cases h60 : 0 ≤ c - u
        ·
          apply byCovers d .P .P .P (a - v) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
        ·
          apply byCovers d .P .P .P (a - v) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      by_cases h61 : 0 ≤ -a + v
      ·
        by_cases h62 : 0 ≤ c - u
        ·
          apply byCovers d .P .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, 0, c, 0, v, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
        ·
          apply byCovers d .P .P .P (0) ⟨0, 0, c, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
      ·
        by_cases h63 : 0 ≤ c - u
        ·
          apply byCovers d .P .P .P (a - v) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, 0, c, 0, v, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
        ·
          apply byCovers d .P .P .P (a - v) ⟨a, 0, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
          · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
          · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]

theorem cut_PPB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .P .B a b c u v w (q i) ≤ budget .P .P .B a b c u v w := by
  by_cases h64 : 0 ≤ a - w
  ·
    by_cases h65 : 0 ≤ -b + v
    ·
      by_cases h66 : 0 ≤ v - w
      ·
        apply byCovers d .P .P .B (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
      ·
        apply byCovers d .P .P .B (-v + w) ⟨0, 0, 0, u, 0, w⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      by_cases h67 : 0 ≤ v - w
      ·
        apply byCovers d .P .P .B (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
      ·
        apply byCovers d .P .P .B (-v + w) ⟨0, 0, 0, u, 0, w⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
  ·
    by_cases h68 : 0 ≤ -b + v
    ·
      by_cases h69 : 0 ≤ -a + v
      ·
        apply byCovers d .P .P .B (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        apply byCovers d .P .P .B (a - v) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      by_cases h70 : 0 ≤ -a + v
      ·
        apply byCovers d .P .P .B (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
      ·
        apply byCovers d .P .P .B (a - v) ⟨a, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
        · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
        · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ v by omega), mul_nonneg (show (0:ℤ) ≤ v by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]

theorem cut_PBA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .B .A a b c u v w (q i) ≤ budget .P .B .A a b c u v w := by
  by_cases h71 : 0 ≤ a - w
  ·
    by_cases h72 : 0 ≤ -b + v
    ·
      apply byCovers d .P .B .A (0) ⟨a, b, 0, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      apply byCovers d .P .B .A (0) ⟨a, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
  ·
    by_cases h73 : 0 ≤ -b + v
    ·
      apply byCovers d .P .B .A (0) ⟨a, b, 0, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .P .B .A (0) ⟨a, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]

theorem cut_PBP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .B .P a b c u v w (q i) ≤ budget .P .B .P a b c u v w := by
  by_cases h74 : 0 ≤ a - w
  ·
    by_cases h75 : 0 ≤ -b + v
    ·
      apply byCovers d .P .B .P (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      apply byCovers d .P .B .P (0) ⟨a, 0, c, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
  ·
    by_cases h76 : 0 ≤ -b + v
    ·
      apply byCovers d .P .B .P (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega), mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .P .B .P (0) ⟨a, 0, c, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]

theorem cut_PBB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .P .B .B a b c u v w (q i) ≤ budget .P .B .B a b c u v w := by
  by_cases h77 : 0 ≤ a - w
  ·
    by_cases h78 : 0 ≤ -b + v
    ·
      apply byCovers d .P .B .B (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
    ·
      apply byCovers d .P .B .B (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ c by omega) (show (0:ℤ) ≤ w by omega), mul_nonneg (show (0:ℤ) ≤ w by omega) (show (0:ℤ) ≤ -a - b - c + u + v + w by omega)]
  ·
    by_cases h79 : 0 ≤ -b + v
    ·
      apply byCovers d .P .B .B (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .P .B .B (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ u by omega)]

theorem cut_BAA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .A .A a b c u v w (q i) ≤ budget .B .A .A a b c u v w := by
  by_cases h80 : 0 ≤ -b + v
  ·
    by_cases h81 : 0 ≤ a - u
    ·
      apply byCovers d .B .A .A (0) ⟨0, 0, 0, u, 0, 0⟩ ⟨a, b, 0, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .B .A .A (0) ⟨a, 0, 0, 0, 0, 0⟩ ⟨0, b, 0, u, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    by_cases h82 : 0 ≤ a - u
    ·
      apply byCovers d .B .A .A (0) ⟨0, 0, 0, u, 0, 0⟩ ⟨a, 0, 0, 0, v, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .B .A .A (0) ⟨a, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, u, v, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ v by omega)]

theorem cut_BAP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .A .P a b c u v w (q i) ≤ budget .B .A .P a b c u v w := by
  by_cases h83 : 0 ≤ -b + v
  ·
    by_cases h84 : 0 ≤ a + c - u
    ·
      apply byCovers d .B .A .P (0) ⟨0, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .B .A .P (0) ⟨a, 0, c, 0, 0, 0⟩ ⟨0, b, 0, u, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    by_cases h85 : 0 ≤ a + c - u
    ·
      apply byCovers d .B .A .P (0) ⟨0, 0, 0, u, 0, 0⟩ ⟨a, 0, c, 0, v, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .B .A .P (0) ⟨a, 0, c, 0, 0, 0⟩ ⟨0, 0, 0, u, v, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ a by omega) (show (0:ℤ) ≤ v by omega)]

theorem cut_BAB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .A .B a b c u v w (q i) ≤ budget .B .A .B a b c u v w := by
  by_cases h86 : 0 ≤ -b + v
  ·
    apply byCovers d .B .A .B (0) ⟨0, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    apply byCovers d .B .A .B (0) ⟨0, 0, 0, u, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_BPA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .P .A a b c u v w (q i) ≤ budget .B .P .A a b c u v w := by
  by_cases h87 : 0 ≤ -b + v
  ·
    by_cases h88 : 0 ≤ a - u
    ·
      apply byCovers d .B .P .A (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, 0, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
    ·
      apply byCovers d .B .P .A (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, 0, 0, 0, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
  ·
    by_cases h89 : 0 ≤ a - u
    ·
      apply byCovers d .B .P .A (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, 0, 0, 0, v, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
    ·
      apply byCovers d .B .P .A (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, 0, 0, 0, v, 0⟩
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
      · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
      · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_BPP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .P .P a b c u v w (q i) ≤ budget .B .P .P a b c u v w := by
  by_cases h90 : 0 ≤ -b + v
  ·
    apply byCovers d .B .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
  ·
    apply byCovers d .B .P .P (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, 0, c, 0, v, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_BPB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .P .B a b c u v w (q i) ≤ budget .B .P .B a b c u v w := by
  by_cases h91 : 0 ≤ -b + v
  ·
    apply byCovers d .B .P .B (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    apply byCovers d .B .P .B (0) ⟨0, 0, 0, u, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_BBA {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .B .A a b c u v w (q i) ≤ budget .B .B .A a b c u v w := by
  by_cases h92 : 0 ≤ -b + v
  ·
    apply byCovers d .B .B .A (0) ⟨a, b, 0, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
  ·
    apply byCovers d .B .B .A (0) ⟨a, 0, 0, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_BBP {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .B .P a b c u v w (q i) ≤ budget .B .B .P a b c u v w := by
  by_cases h93 : 0 ≤ -b + v
  ·
    apply byCovers d .B .B .P (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ u by omega)]
  ·
    apply byCovers d .B .B .P (0) ⟨a, 0, c, 0, v, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem cut_BBB {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (orient : a+b+c ≤ u+v+w) (d : RankData q a b c u v w) :
    ∑ i, loss .B .B .B a b c u v w (q i) ≤ budget .B .B .B a b c u v w := by
  by_cases h94 : 0 ≤ -b + v
  ·
    apply byCovers d .B .B .B (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []
  ·
    apply byCovers d .B .B .B (0) ⟨a, b, c, 0, 0, 0⟩ ⟨a, b, c, 0, 0, 0⟩
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · dsimp [Cover.allowed]; repeat' apply And.intro <;> try omega
    · intro n hn hN hm; dsimp [loss, pick, Cover.size, pos]; omega
    · dsimp [budget, pick, Cover.area]; (try split_ifs) <;> first | omega | nlinarith only []

theorem all27 {N : ℕ} (q : Fin N → ℤ) (a b c u v w : ℤ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hu : 0<u) (hv : 0<v) (hw : 0<w) (orient : a+b+c≤u+v+w) (d : RankData q a b c u v w) (z t f : Mode) : ∑ i, loss z t f a b c u v w (q i) ≤ budget z t f a b c u v w := by
  cases z <;> cases t <;> cases f
  · exact cut_AAA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_AAP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_AAB q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_APA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_APP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_APB q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_ABA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_ABP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_ABB q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PAA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PAP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PAB q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PPA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PPP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PPB q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PBA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PBP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_PBB q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BAA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BAP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BAB q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BPA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BPP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BPB q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BBA q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BBP q a b c u v w ha hb hc hu hv hw orient d
  · exact cut_BBB q a b c u v w ha hb hc hu hv hw orient d
#print axioms all27
end FerrersCuts
