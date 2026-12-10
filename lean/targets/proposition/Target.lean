import Mathlib

/-- Adjacent cells have Manhattan distance one. -/
def GuptaMedianBand.Adjacent {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) +
      Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) = 1

/-- The sum of the two one-based grid coordinates. -/
def GuptaMedianBand.antidiagonal {m n : ℕ} (v : Fin m × Fin n) : ℤ :=
  ((v.1.val : ℤ) + 1) + ((v.2.val : ℤ) + 1)

/-- An integer median has at most half the cells strictly on either side. -/
def GuptaMedianBand.IsMedian {m n : ℕ} (f : Fin m × Fin n → ℤ) (k : ℤ) : Prop :=
  2 * (Finset.univ.filter (fun v => f v < k)).card ≤ m * n ∧
    2 * (Finset.univ.filter (fun v => k < f v)).card ≤ m * n

/-- Count cells within integer distance at most t − 1 of the chosen centre. -/
def GuptaMedianBand.band {m n : ℕ} (f : Fin m × Fin n → ℤ) (k : ℤ) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => Int.natAbs (f v - k) ≤ t - 1)).card

/-- Gupta's band inequality from the paragraph after Conjecture 4.6. -/
def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ), 1 ≤ n → n ≤ m →
    ∀ (φ : Fin m × Fin n → ℤ),
      (∀ u v, GuptaMedianBand.Adjacent u v → Int.natAbs (φ u - φ v) ≤ 1) →
      ∀ (kφ ka : ℤ), GuptaMedianBand.IsMedian φ kφ →
        GuptaMedianBand.IsMedian (GuptaMedianBand.antidiagonal (m := m) (n := n)) ka →
        ∀ (t : ℕ), 1 ≤ t →
          GuptaMedianBand.band (GuptaMedianBand.antidiagonal (m := m) (n := n)) ka t ≤
            GuptaMedianBand.band φ kφ t
