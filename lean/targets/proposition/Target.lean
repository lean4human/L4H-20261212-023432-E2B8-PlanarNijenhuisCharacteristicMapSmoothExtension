import Mathlib

def wishpool_target_prop : Prop :=
  let Point := ℝ × ℝ
  let partialX : (Point → ℝ) → Point → ℝ :=
    fun h p => deriv (fun t : ℝ => h (t, p.2)) p.1
  let partialY : (Point → ℝ) → Point → ℝ :=
    fun h p => deriv (fun t : ℝ => h (p.1, t)) p.2
  ∀ (p : Point) (u : Set Point) (f : Point → ℝ),
    IsOpen u → p ∈ u → ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) f u → partialY f p = 0 →
    let regular : Set Point := {z ∈ u | partialY f z ≠ 0}
    u ⊆ closure regular →
    let quotient : Point → ℝ := fun z =>
      (f z - partialX f z * (z.1 + partialX f z)) / partialY f z
    let mixedPartial : List Bool → Point → ℝ := fun directions =>
      directions.foldr (fun alongY h => if alongY then partialY h else partialX h) quotient
    (∃ (v : Set Point) (g : Point → ℝ),
      IsOpen v ∧ p ∈ v ∧ v ⊆ u ∧ ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g v ∧
        ∀ z ∈ v, z ∈ regular → g z = quotient z) ↔
    (∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ u ∧
      ∀ directions : List Bool, ∃ C : ℝ, 0 ≤ C ∧
        (∀ z ∈ Metric.ball p r, z ∈ regular → |mixedPartial directions z| ≤ C) ∧
        (∀ z ∈ Metric.ball p r, z ∈ regular →
          ∀ w ∈ Metric.ball p r, w ∈ regular →
            |mixedPartial directions w - mixedPartial directions z -
              mixedPartial (false :: directions) z * (w.1 - z.1) -
              mixedPartial (true :: directions) z * (w.2 - z.2)| ≤
              C * (dist z w)^2))
