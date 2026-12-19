import Target

private abbrev Pt := ℝ × ℝ

private noncomputable def pX (h : Pt → ℝ) (p : Pt) : ℝ :=
  deriv (fun t : ℝ => h (t, p.2)) p.1

private noncomputable def pY (h : Pt → ℝ) (p : Pt) : ℝ :=
  deriv (fun t : ℝ => h (p.1, t)) p.2

private noncomputable def mp (q : Pt → ℝ) (dirs : List Bool) : Pt → ℝ :=
  dirs.foldr (fun alongY h => if alongY then pY h else pX h) q

private lemma hasDerivAt_pX {h : Pt → ℝ} {L : Pt →L[ℝ] ℝ} {z : Pt}
    (hh : HasFDerivAt h L z) : pX h z = L (1, 0) := by
  have h1 : HasDerivAt (fun t : ℝ => (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (hh.comp_hasDerivAt z.1 h1).deriv

private lemma hasDerivAt_pY {h : Pt → ℝ} {L : Pt →L[ℝ] ℝ} {z : Pt}
    (hh : HasFDerivAt h L z) : pY h z = L (0, 1) := by
  have h1 : HasDerivAt (fun t : ℝ => (z.1, t)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact (hh.comp_hasDerivAt z.2 h1).deriv

private lemma pX_eq_fderiv {h : Pt → ℝ} {u : Set Pt} (hu : IsOpen u)
    (hh : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) h u) :
    Set.EqOn (pX h) (fun z => fderiv ℝ h z (1, 0)) u := by
  intro z hz
  have hdiff : DifferentiableAt ℝ h z :=
    (hh.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hz)
  exact hasDerivAt_pX hdiff.hasFDerivAt

private lemma pY_eq_fderiv {h : Pt → ℝ} {u : Set Pt} (hu : IsOpen u)
    (hh : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) h u) :
    Set.EqOn (pY h) (fun z => fderiv ℝ h z (0, 1)) u := by
  intro z hz
  have hdiff : DifferentiableAt ℝ h z :=
    (hh.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hz)
  exact hasDerivAt_pY hdiff.hasFDerivAt

private lemma contDiffOn_pX {h : Pt → ℝ} {u : Set Pt} (hu : IsOpen u)
    (hh : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) h u) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (pX h) u := by
  have hf : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fderivWithin ℝ h u) u :=
    hh.fderivWithin hu.uniqueDiffOn (by simp)
  have hf' : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fun z => fderiv ℝ h z (1, 0)) u := by
    have h1 : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fun z => fderivWithin ℝ h u z (1, 0)) u :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Pt)).contDiff.comp_contDiffOn hf
    refine h1.congr fun z hz => ?_
    rw [fderivWithin_of_isOpen hu hz]
  exact hf'.congr (pX_eq_fderiv hu hh)

private lemma contDiffOn_pY {h : Pt → ℝ} {u : Set Pt} (hu : IsOpen u)
    (hh : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) h u) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (pY h) u := by
  have hf : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fderivWithin ℝ h u) u :=
    hh.fderivWithin hu.uniqueDiffOn (by simp)
  have hf' : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fun z => fderiv ℝ h z (0, 1)) u := by
    have h1 : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fun z => fderivWithin ℝ h u z (0, 1)) u :=
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Pt)).contDiff.comp_contDiffOn hf
    refine h1.congr fun z hz => ?_
    rw [fderivWithin_of_isOpen hu hz]
  exact hf'.congr (pY_eq_fderiv hu hh)

private lemma contDiffOn_mp {g : Pt → ℝ} {u : Set Pt} (hu : IsOpen u)
    (hg : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g u) :
    ∀ dirs : List Bool, ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (mp g dirs) u
  | [] => hg
  | false :: ds => contDiffOn_pX hu (contDiffOn_mp hu hg ds)
  | true :: ds => contDiffOn_pY hu (contDiffOn_mp hu hg ds)

private lemma pX_congr_open {g q : Pt → ℝ} {w : Set Pt} (hw : IsOpen w)
    (heq : Set.EqOn g q w) : Set.EqOn (pX g) (pX q) w := by
  intro z hz
  have h1 : (fun t : ℝ => g (t, z.2)) =ᶠ[nhds z.1] (fun t : ℝ => q (t, z.2)) := by
    have hc : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
    have hmem : (fun t : ℝ => (t, z.2)) ⁻¹' w ∈ nhds z.1 :=
      (hw.preimage hc).mem_nhds hz
    exact Filter.eventually_of_mem hmem fun t ht => heq ht
  exact h1.deriv_eq

private lemma pY_congr_open {g q : Pt → ℝ} {w : Set Pt} (hw : IsOpen w)
    (heq : Set.EqOn g q w) : Set.EqOn (pY g) (pY q) w := by
  intro z hz
  have h1 : (fun t : ℝ => g (z.1, t)) =ᶠ[nhds z.2] (fun t : ℝ => q (z.1, t)) := by
    have hc : Continuous (fun t : ℝ => (z.1, t)) := continuous_const.prodMk continuous_id
    have hmem : (fun t : ℝ => (z.1, t)) ⁻¹' w ∈ nhds z.2 :=
      (hw.preimage hc).mem_nhds hz
    exact Filter.eventually_of_mem hmem fun t ht => heq ht
  exact h1.deriv_eq

private lemma mp_congr_open {g q : Pt → ℝ} {w : Set Pt} (hw : IsOpen w)
    (heq : Set.EqOn g q w) : ∀ dirs : List Bool, Set.EqOn (mp g dirs) (mp q dirs) w
  | [] => heq
  | false :: ds => pX_congr_open hw (mp_congr_open hw heq ds)
  | true :: ds => pY_congr_open hw (mp_congr_open hw heq ds)

private lemma fderiv_apply_pt {h : Pt → ℝ} {L : Pt →L[ℝ] ℝ} {z : Pt}
    (hh : HasFDerivAt h L z) (v : Pt) :
    L v = pX h z * v.1 + pY h z * v.2 := by
  have hv : v = v.1 • ((1, 0) : Pt) + v.2 • ((0, 1) : Pt) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hasDerivAt_pX hh, hasDerivAt_pY hh]
  ring

private lemma taylor_quad_bound {h : Pt → ℝ} {v : Set Pt} {p : Pt} {r : ℝ}
    (hv : IsOpen v) (hsub : Metric.closedBall p r ⊆ v)
    (hh : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) h v) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ z ∈ Metric.closedBall p r, |h z| ≤ C) ∧
      (∀ z ∈ Metric.closedBall p r, ∀ w ∈ Metric.closedBall p r,
        |h w - h z - pX h z * (w.1 - z.1) - pY h z * (w.2 - z.2)| ≤ C * (dist z w) ^ 2) := by
  have hcomp : IsCompact (Metric.closedBall p r) := isCompact_closedBall p r
  have hconv : Convex ℝ (Metric.closedBall p r) := convex_closedBall p r
  obtain ⟨C₁, hC₁⟩ := hcomp.exists_bound_of_continuousOn (hh.continuousOn.mono hsub)
  have hf1 : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fderiv ℝ h) v := by
    have h1 : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fderivWithin ℝ h v) v :=
      hh.fderivWithin hv.uniqueDiffOn (by simp)
    exact h1.congr fun z hz => (fderivWithin_of_isOpen hv hz).symm
  have hf2 : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fderiv ℝ (fderiv ℝ h)) v := by
    have h1 : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fderivWithin ℝ (fderiv ℝ h) v) v :=
      hf1.fderivWithin hv.uniqueDiffOn (by simp)
    exact h1.congr fun z hz => (fderivWithin_of_isOpen hv hz).symm
  have hcont2 : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ h) z‖) (Metric.closedBall p r) := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (hf2.continuousOn.mono hsub) z hz ε hε
    refine ⟨δ, hδ, fun y hy hdist => ?_⟩
    rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans_lt (by simpa [dist_eq_norm] using hball y hy hdist)
  obtain ⟨C₂, hC₂⟩ := hcomp.exists_bound_of_continuousOn hcont2
  set M := max 0 (max C₁ C₂)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hC1M : C₁ ≤ M := (le_max_left C₁ C₂).trans (le_max_right 0 _)
  have hC2M : C₂ ≤ M := (le_max_right C₁ C₂).trans (le_max_right 0 _)
  refine ⟨M, hM0, ?_, ?_⟩
  · intro z hz
    have := hC₁ z hz
    rw [Real.norm_eq_abs] at this
    exact this.trans hC1M
  · intro z hz w hw
    have hlip_df : ∀ x ∈ Metric.closedBall p r, ∀ y ∈ Metric.closedBall p r,
        ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ M * ‖x - y‖ := by
      intro x hx y hy
      have hfd : ∀ u ∈ Metric.closedBall p r,
          HasFDerivWithinAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) u) (Metric.closedBall p r) u := by
        intro u hu
        exact ((hf1.differentiableOn (by simp)).differentiableAt (hv.mem_nhds (hsub hu))).hasFDerivAt.hasFDerivWithinAt
      have hbd : ∀ u ∈ Metric.closedBall p r, ‖fderiv ℝ (fderiv ℝ h) u‖ ≤ M := by
        intro u hu
        have h2 := hC₂ u hu
        rw [Real.norm_eq_abs] at h2
        exact (le_abs_self _).trans (h2.trans hC2M)
      exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hbd hy hx
    let γ : ℝ → Pt := fun t => z + t • (w - z)
    let φ : ℝ → ℝ := fun t => h (γ t) - h z - t * (pX h z * (w.1 - z.1) + pY h z * (w.2 - z.2))
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall p r := by
      intro t ht
      have h1 : γ t = (1 - t) • z + t • w := by
        simp [γ, sub_smul, smul_sub]; abel
      rw [h1]
      exact hconv hz hw (by linarith [ht.2]) ht.1 (by ring)
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ ((fderiv ℝ h (γ t) - fderiv ℝ h z) (w - z)) (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      have hγt : HasDerivAt γ (w - z) t := by
        have h1 : HasDerivAt (fun s : ℝ => s • (w - z)) ((1 : ℝ) • (w - z)) t :=
          (hasDerivAt_id t).smul_const (w - z)
        simpa [γ] using h1.const_add z
      have hhγ : HasFDerivAt h (fderiv ℝ h (γ t)) (γ t) :=
        ((hh.differentiableOn (by simp)).differentiableAt (hv.mem_nhds (hsub (hγ_mem t ht)))).hasFDerivAt
      have hhz : HasFDerivAt h (fderiv ℝ h z) z :=
        ((hh.differentiableOn (by simp)).differentiableAt (hv.mem_nhds (hsub hz))).hasFDerivAt
      have hcomp_d : HasDerivAt (fun s => h (γ s)) (fderiv ℝ h (γ t) (w - z)) t :=
        hhγ.comp_hasDerivAt t hγt
      have hlin : HasDerivAt (fun s : ℝ => s * (pX h z * (w.1 - z.1) + pY h z * (w.2 - z.2)))
          (1 * (pX h z * (w.1 - z.1) + pY h z * (w.2 - z.2))) t :=
        (hasDerivAt_id t).mul_const _
      have hsub_d := (hcomp_d.sub_const (h z)).sub hlin
      have hfz : fderiv ℝ h z (w - z) = pX h z * (w.1 - z.1) + pY h z * (w.2 - z.2) :=
        fderiv_apply_pt hhz (w - z)
      have heq : fderiv ℝ h (γ t) (w - z) - 1 * (pX h z * (w.1 - z.1) + pY h z * (w.2 - z.2)) =
          (fderiv ℝ h (γ t) - fderiv ℝ h z) (w - z) := by
        simp [hfz]
      rw [heq] at hsub_d
      exact hsub_d.hasDerivWithinAt
    have hφ_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(fderiv ℝ h (γ t) - fderiv ℝ h z) (w - z)‖ ≤ M * ‖w - z‖ ^ 2 := by
      intro t ht
      calc ‖(fderiv ℝ h (γ t) - fderiv ℝ h z) (w - z)‖
          ≤ ‖fderiv ℝ h (γ t) - fderiv ℝ h z‖ * ‖w - z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖γ t - z‖) * ‖w - z‖ := by
            gcongr; exact hlip_df (γ t) (hγ_mem t ht) z hz
        _ = M * (|t| * ‖w - z‖) * ‖w - z‖ := by
            have : γ t - z = t • (w - z) := by simp [γ]
            rw [this, norm_smul, Real.norm_eq_abs]
        _ ≤ M * (1 * ‖w - z‖) * ‖w - z‖ := by
            have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
            gcongr
        _ = M * ‖w - z‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bd (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hφ0 : φ 0 = 0 := by simp [φ, γ]
    have hφ1 : φ 1 = h w - h z - pX h z * (w.1 - z.1) - pY h z * (w.2 - z.2) := by
      simp [φ, γ]; ring
    rw [hφ1, hφ0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
    have hdist : ‖w - z‖ = dist z w := by rw [dist_comm, dist_eq_norm]
    rwa [hdist] at hmvt

private lemma lip_of_quad_bounds {S : Set Pt} {h hx hy : Pt → ℝ} {C Cx Cy R : ℝ}
    (hR : ∀ z ∈ S, ∀ w ∈ S, dist z w ≤ R)
    (hC : 0 ≤ C) (hCx : ∀ z ∈ S, |hx z| ≤ Cx) (hCy : ∀ z ∈ S, |hy z| ≤ Cy)
    (htay : ∀ z ∈ S, ∀ w ∈ S, |h w - h z - hx z * (w.1 - z.1) - hy z * (w.2 - z.2)| ≤ C * (dist z w) ^ 2) :
    ∀ z ∈ S, ∀ w ∈ S, |h w - h z| ≤ (C * R + Cx + Cy) * dist z w := by
  intro z hz w hw
  have h1 : |w.1 - z.1| ≤ dist z w := by
    rw [← Real.dist_eq, dist_comm, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |w.2 - z.2| ≤ dist z w := by
    rw [← Real.dist_eq, dist_comm, Prod.dist_eq]
    exact le_max_right _ _
  have hd : 0 ≤ dist z w := dist_nonneg
  have htri : |h w - h z| ≤
      |h w - h z - hx z * (w.1 - z.1) - hy z * (w.2 - z.2)| +
      |hx z * (w.1 - z.1)| + |hy z * (w.2 - z.2)| := by
    have : h w - h z = (h w - h z - hx z * (w.1 - z.1) - hy z * (w.2 - z.2)) +
        hx z * (w.1 - z.1) + hy z * (w.2 - z.2) := by ring
    calc |h w - h z|
        = |(h w - h z - hx z * (w.1 - z.1) - hy z * (w.2 - z.2)) +
            hx z * (w.1 - z.1) + hy z * (w.2 - z.2)| := by rw [← this]
      _ ≤ |(h w - h z - hx z * (w.1 - z.1) - hy z * (w.2 - z.2)) + hx z * (w.1 - z.1)| +
            |hy z * (w.2 - z.2)| := abs_add_le _ _
      _ ≤ |h w - h z - hx z * (w.1 - z.1) - hy z * (w.2 - z.2)| +
            |hx z * (w.1 - z.1)| + |hy z * (w.2 - z.2)| := by linarith [abs_add_le (h w - h z - hx z * (w.1 - z.1) - hy z * (w.2 - z.2)) (hx z * (w.1 - z.1))]
  calc |h w - h z|
      ≤ C * (dist z w) ^ 2 + |hx z| * |w.1 - z.1| + |hy z| * |w.2 - z.2| := by
          rw [abs_mul, abs_mul] at htri
          linarith [htay z hz w hw]
    _ ≤ C * (R * dist z w) + Cx * dist z w + Cy * dist z w := by
          have hsq : (dist z w) ^ 2 ≤ R * dist z w := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hR z hz w hw) hd
          have hxa : |hx z| * |w.1 - z.1| ≤ Cx * dist z w :=
            mul_le_mul (hCx z hz) h1 (abs_nonneg _) (le_trans (abs_nonneg _) (hCx z hz))
          have hya : |hy z| * |w.2 - z.2| ≤ Cy * dist z w :=
            mul_le_mul (hCy z hz) h2 (abs_nonneg _) (le_trans (abs_nonneg _) (hCy z hz))
          nlinarith
    _ = (C * R + Cx + Cy) * dist z w := by ring

private lemma extend_from_dense_lip {v S : Set Pt} {h : Pt → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hdense : v ⊆ closure S)
    (hlip : ∀ z ∈ S, ∀ w ∈ S, |h w - h z| ≤ K * dist z w) :
    ∃ H : Pt → ℝ,
      (∀ z ∈ v, Filter.Tendsto h (nhdsWithin z S) (nhds (H z))) ∧
      (∀ z ∈ S, z ∈ v → H z = h z) ∧
      (∀ z ∈ v, ∀ w ∈ v, |H w - H z| ≤ K * dist z w) := by
  let H : Pt → ℝ := fun z => Filter.limUnder (nhdsWithin z S) h
  have hconv : ∀ z ∈ v, Filter.Tendsto h (nhdsWithin z S) (nhds (H z)) := by
    intro z hz
    have hne : (nhdsWithin z S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hz)
    have hcauchy : Cauchy (Filter.map h (nhdsWithin z S)) := by
      rw [Metric.cauchy_iff]
      refine ⟨hne.map h, fun ε hε => ?_⟩
      set δ := ε / (2 * (K + 1))
      have hδ : 0 < δ := by positivity
      refine ⟨h '' (S ∩ Metric.ball z δ), ?_, ?_⟩
      · exact Filter.image_mem_map (inter_mem_nhdsWithin S (Metric.ball_mem_nhds z hδ))
      · rintro _ ⟨a, ⟨ha2, ha1⟩, rfl⟩ _ ⟨b, ⟨hb2, hb1⟩, rfl⟩
        rw [Real.dist_eq]
        have hab : dist a b < 2 * δ := by
          calc dist a b ≤ dist a z + dist z b := dist_triangle a z b
            _ = dist a z + dist b z := by rw [dist_comm z b]
            _ < δ + δ := add_lt_add ha1 hb1
            _ = 2 * δ := by ring
        calc |h a - h b| = |h b - h a| := abs_sub_comm _ _
          _ ≤ K * dist a b := hlip a ha2 b hb2
          _ ≤ (K + 1) * dist a b := by nlinarith [dist_nonneg (x := a) (y := b)]
          _ < (K + 1) * (2 * δ) := mul_lt_mul_of_pos_left hab (by linarith)
          _ = ε := by dsimp [δ]; field_simp
    obtain ⟨y, hy⟩ := CompleteSpace.complete hcauchy
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  refine ⟨H, hconv, ?_, ?_⟩
  · intro z hzS hzv
    have ht1 : Filter.Tendsto h (nhdsWithin z S) (nhds (h z)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε / (K + 1), by positivity, fun x hx hxz => ?_⟩
      rw [Real.dist_eq]
      calc |h x - h z| ≤ K * dist z x := hlip z hzS x hx
        _ = K * dist x z := by rw [dist_comm]
        _ ≤ (K + 1) * dist x z := by nlinarith [dist_nonneg (x := x) (y := z)]
        _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hxz (by linarith)
        _ = ε := by field_simp
    have hne : (nhdsWithin z S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hzv)
    exact tendsto_nhds_unique (hconv z hzv) ht1
  · intro z hz w hw
    have hne_z : (nhdsWithin z S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hz)
    have hne_w : (nhdsWithin w S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hw)
    have h1 : ∀ z' ∈ S, |H w - h z'| ≤ K * dist z' w := by
      intro z' hz'
      have ht_lhs : Filter.Tendsto (fun w' => |h w' - h z'|) (nhdsWithin w S) (nhds |H w - h z'|) :=
        ((hconv w hw).sub tendsto_const_nhds).abs
      have ht_rhs : Filter.Tendsto (fun w' => K * dist z' w') (nhdsWithin w S) (nhds (K * dist z' w)) :=
        tendsto_const_nhds.mul ((continuous_const.dist continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      exact le_of_tendsto_of_tendsto ht_lhs ht_rhs (Filter.eventually_of_mem self_mem_nhdsWithin fun w' hw' => hlip z' hz' w' hw')
    have ht_lhs2 : Filter.Tendsto (fun z' => |H w - h z'|) (nhdsWithin z S) (nhds |H w - H z|) :=
      (tendsto_const_nhds.sub (hconv z hz)).abs
    have ht_rhs2 : Filter.Tendsto (fun z' => K * dist z' w) (nhdsWithin z S) (nhds (K * dist z w)) :=
      tendsto_const_nhds.mul ((continuous_id.dist continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact le_of_tendsto_of_tendsto ht_lhs2 ht_rhs2 (Filter.eventually_of_mem self_mem_nhdsWithin h1)

private lemma pass_taylor_to_dense {v S : Set Pt} {h hx hy H Hx Hy : Pt → ℝ} {C : ℝ}
    (hdense : v ⊆ closure S)
    (hh : ∀ z ∈ v, Filter.Tendsto h (nhdsWithin z S) (nhds (H z)))
    (hhx : ∀ z ∈ v, Filter.Tendsto hx (nhdsWithin z S) (nhds (Hx z)))
    (hhy : ∀ z ∈ v, Filter.Tendsto hy (nhdsWithin z S) (nhds (Hy z)))
    (htay : ∀ z ∈ S, ∀ w ∈ S, |h w - h z - hx z * (w.1 - z.1) - hy z * (w.2 - z.2)| ≤ C * (dist z w) ^ 2) :
    ∀ z ∈ v, ∀ w ∈ v, |H w - H z - Hx z * (w.1 - z.1) - Hy z * (w.2 - z.2)| ≤ C * (dist z w) ^ 2 := by
  intro z hz w hw
  have hne_z : (nhdsWithin z S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hz)
  have hne_w : (nhdsWithin w S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hw)
  have hstep1 : ∀ z' ∈ S, |H w - h z' - hx z' * (w.1 - z'.1) - hy z' * (w.2 - z'.2)| ≤ C * (dist z' w) ^ 2 := by
    intro z' hz'
    have hfst : Filter.Tendsto (fun w' : Pt => w'.1) (nhdsWithin w S) (nhds w.1) :=
      continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsnd : Filter.Tendsto (fun w' : Pt => w'.2) (nhdsWithin w S) (nhds w.2) :=
      continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_l : Filter.Tendsto (fun w' : Pt => |h w' - h z' - hx z' * (w'.1 - z'.1) - hy z' * (w'.2 - z'.2)|)
        (nhdsWithin w S) (nhds |H w - h z' - hx z' * (w.1 - z'.1) - hy z' * (w.2 - z'.2)|) :=
      ((((hh w hw).sub tendsto_const_nhds).sub (tendsto_const_nhds.mul (hfst.sub tendsto_const_nhds))).sub
        (tendsto_const_nhds.mul (hsnd.sub tendsto_const_nhds))).abs
    have ht_r : Filter.Tendsto (fun w' : Pt => C * (dist z' w') ^ 2) (nhdsWithin w S) (nhds (C * (dist z' w) ^ 2)) :=
      tendsto_const_nhds.mul (((continuous_const.dist continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pow 2)
    exact le_of_tendsto_of_tendsto ht_l ht_r (Filter.eventually_of_mem self_mem_nhdsWithin fun w' hw' => htay z' hz' w' hw')
  have hfst2 : Filter.Tendsto (fun z' : Pt => z'.1) (nhdsWithin z S) (nhds z.1) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd2 : Filter.Tendsto (fun z' : Pt => z'.2) (nhdsWithin z S) (nhds z.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht_l2 : Filter.Tendsto (fun z' : Pt => |H w - h z' - hx z' * (w.1 - z'.1) - hy z' * (w.2 - z'.2)|)
      (nhdsWithin z S) (nhds |H w - H z - Hx z * (w.1 - z.1) - Hy z * (w.2 - z.2)|) :=
    ((((tendsto_const_nhds.sub (hh z hz)).sub ((hhx z hz).mul (tendsto_const_nhds.sub hfst2))).sub
      ((hhy z hz).mul (tendsto_const_nhds.sub hsnd2)))).abs
  have ht_r2 : Filter.Tendsto (fun z' : Pt => C * (dist z' w) ^ 2) (nhdsWithin z S) (nhds (C * (dist z w) ^ 2)) :=
    tendsto_const_nhds.mul (((continuous_id.dist continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pow 2)
  exact le_of_tendsto_of_tendsto ht_l2 ht_r2 (Filter.eventually_of_mem self_mem_nhdsWithin hstep1)

private noncomputable def linFromPartials (a b : ℝ) : Pt →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_of_quad_taylor {v : Set Pt} {H Hx Hy : Pt → ℝ} {C : ℝ} {z : Pt}
    (hv : IsOpen v) (hz : z ∈ v) (hC : 0 ≤ C)
    (htay : ∀ w ∈ v, |H w - H z - Hx z * (w.1 - z.1) - Hy z * (w.2 - z.2)| ≤ C * (dist z w) ^ 2) :
    HasFDerivAt H (linFromPartials (Hx z) (Hy z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hmem : {y : Pt | z + y ∈ v} ∈ nhds (0 : Pt) := by
    have hc_add : Continuous (fun y : Pt => z + y) := continuous_const.add continuous_id
    exact (hv.preimage hc_add).mem_nhds (by simpa using hz)
  have hball : Metric.ball (0 : Pt) (c / (C + 1)) ∈ nhds (0 : Pt) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [Filter.inter_mem hmem hball] with y ⟨hyv, hyb⟩
  have hy_lt : ‖y‖ < c / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hyb
  have h1 := htay (z + y) hyv
  have heq : H (z + y) - H z - linFromPartials (Hx z) (Hy z) y =
      H (z + y) - H z - Hx z * ((z + y).1 - z.1) - Hy z * ((z + y).2 - z.2) := by
    simp [linFromPartials]; ring
  have hdist : dist z (z + y) = ‖y‖ := by
    rw [dist_eq_norm]; simp
  rw [heq, Real.norm_eq_abs]
  rw [hdist] at h1
  calc |H (z + y) - H z - Hx z * ((z + y).1 - z.1) - Hy z * ((z + y).2 - z.2)|
      ≤ C * ‖y‖ ^ 2 := h1
    _ ≤ (C + 1) * (‖y‖ * ‖y‖) := by rw [sq]; nlinarith [norm_nonneg y]
    _ ≤ (C + 1) * ((c / (C + 1)) * ‖y‖) := by
        have : ‖y‖ * ‖y‖ ≤ (c / (C + 1)) * ‖y‖ := mul_le_mul_of_nonneg_right hy_lt.le (norm_nonneg y)
        nlinarith
    _ = c * ‖y‖ := by field_simp

private lemma contDiffOn_nat_of_family {v : Set Pt} (hv : IsOpen v)
    (G : List Bool → Pt → ℝ)
    (hcont : ∀ d, ContinuousOn (G d) v)
    (hderiv : ∀ d, ∀ z ∈ v, HasFDerivAt (G d) (linFromPartials (G (false :: d) z) (G (true :: d) z)) z) :
    ∀ (n : ℕ) (d : List Bool), ContDiffOn ℝ n (G d) v := by
  intro n
  induction n with
  | zero =>
    intro d
    exact contDiffOn_zero.mpr (hcont d)
  | succ n ih =>
    intro d
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin (hv.uniqueDiffOn (𝕜 := ℝ))]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact (hderiv d z hz).differentiableAt.differentiableWithinAt
    · simp
    · have heq : Set.EqOn (fderivWithin ℝ (G d) v)
          (fun z => linFromPartials (G (false :: d) z) (G (true :: d) z)) v := by
        intro z hz
        rw [fderivWithin_of_isOpen hv hz]
        exact (hderiv d z hz).fderiv
      refine ContDiffOn.congr ?_ heq
      have h1 : ContDiffOn ℝ n (fun z => G (false :: d) z • ContinuousLinearMap.fst ℝ ℝ ℝ) v :=
        (ih (false :: d)).smul contDiffOn_const
      have h2 : ContDiffOn ℝ n (fun z => G (true :: d) z • ContinuousLinearMap.snd ℝ ℝ ℝ) v :=
        (ih (true :: d)).smul contDiffOn_const
      exact h1.add h2

theorem wishpool_solution : wishpool_target_prop := by
  intro p u f hu hp hf hpy
  dsimp only
  intro hreg_dense
  let regular : Set Pt := {z ∈ u | pY f z ≠ 0}
  let quotient : Pt → ℝ := fun z => (f z - pX f z * (z.1 + pX f z)) / pY f z
  have hreg_open : IsOpen regular := by
    have hcont : ContinuousOn (pY f) u := (contDiffOn_pY hu hf).continuousOn
    exact hcont.isOpen_inter_preimage hu isOpen_ne
  constructor
  · rintro ⟨v, g, hv, hpv, hvu, hg, hgeq⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hv p hpv
    have hcb_sub : Metric.closedBall p (r / 2) ⊆ v :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hb_sub : Metric.ball p (r / 2) ⊆ u :=
      (Metric.ball_subset_closedBall.trans hcb_sub).trans hvu
    refine ⟨r / 2, half_pos hr_pos, hb_sub, fun dirs => ?_⟩
    have hgd : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (mp g dirs) v :=
      contDiffOn_mp hv hg dirs
    obtain ⟨C, hC0, hCb, hCt⟩ := taylor_quad_bound hv hcb_sub hgd
    have hw_open : IsOpen (v ∩ regular) := hv.inter hreg_open
    have heq_vr : Set.EqOn g quotient (v ∩ regular) := fun z hz => hgeq z hz.1 hz.2
    have hmp_eq : ∀ ds, Set.EqOn (mp g ds) (mp quotient ds) (v ∩ regular) :=
      mp_congr_open hw_open heq_vr
    refine ⟨C, hC0, ?_, ?_⟩
    · intro z hzb hzr
      have hzc : z ∈ Metric.closedBall p (r / 2) := Metric.ball_subset_closedBall hzb
      have hzv : z ∈ v := hcb_sub hzc
      change |mp quotient dirs z| ≤ C
      rw [← hmp_eq dirs ⟨hzv, hzr⟩]
      exact hCb z hzc
    · intro z hzb hzr w hwb hwr
      have hzc : z ∈ Metric.closedBall p (r / 2) := Metric.ball_subset_closedBall hzb
      have hwc : w ∈ Metric.closedBall p (r / 2) := Metric.ball_subset_closedBall hwb
      have hzv : z ∈ v := hcb_sub hzc
      have hwv : w ∈ v := hcb_sub hwc
      have he1 := hmp_eq dirs ⟨hzv, hzr⟩
      have he2 := hmp_eq dirs ⟨hwv, hwr⟩
      have hex := hmp_eq (false :: dirs) ⟨hzv, hzr⟩
      have hey := hmp_eq (true :: dirs) ⟨hzv, hzr⟩
      change |mp quotient dirs w - mp quotient dirs z - mp quotient (false :: dirs) z * (w.1 - z.1) - mp quotient (true :: dirs) z * (w.2 - z.2)| ≤ C * dist z w ^ 2
      rw [← he1, ← he2, ← hex, ← hey]
      exact hCt z hzc w hwc
  · rintro ⟨r, hr_pos, hr_sub, hbounds⟩
    let v : Set Pt := Metric.ball p r
    let S : Set Pt := v ∩ regular
    have hv_open : IsOpen v := Metric.isOpen_ball
    have hpv : p ∈ v := Metric.mem_ball_self hr_pos
    have hdense_S : v ⊆ closure S := by
      intro z hzv
      rw [mem_closure_iff]
      intro W hW hzW
      have hWv : IsOpen (W ∩ v) := hW.inter hv_open
      have hzWv : z ∈ W ∩ v := ⟨hzW, hzv⟩
      obtain ⟨x, ⟨hxW, hxv⟩, hxr⟩ := mem_closure_iff.mp (hreg_dense (hr_sub hzv)) (W ∩ v) hWv hzWv
      exact ⟨x, hxW, hxv, hxr⟩
    have hR : ∀ z ∈ S, ∀ w ∈ S, dist z w ≤ 2 * r := by
      intro z hz w hw
      calc dist z w ≤ dist z p + dist p w := dist_triangle z p w
        _ = dist z p + dist w p := by rw [dist_comm p w]
        _ ≤ r + r := add_le_add (le_of_lt hz.1) (le_of_lt hw.1)
        _ = 2 * r := by ring
    have hex_G : ∀ d : List Bool, ∃ H : Pt → ℝ,
        (∀ z ∈ v, Filter.Tendsto (mp quotient d) (nhdsWithin z S) (nhds (H z))) ∧
        (∀ z ∈ S, z ∈ v → H z = mp quotient d z) ∧
        ContinuousOn H v := by
      intro d
      obtain ⟨C, hC0, _, hCt⟩ := hbounds d
      obtain ⟨Cx, hCx0, hCxb, _⟩ := hbounds (false :: d)
      obtain ⟨Cy, hCy0, hCyb, _⟩ := hbounds (true :: d)
      have hlip : ∀ z ∈ S, ∀ w ∈ S, |mp quotient d w - mp quotient d z| ≤ (C * (2 * r) + Cx + Cy) * dist z w :=
        lip_of_quad_bounds hR hC0 (fun z hz => hCxb z hz.1 hz.2) (fun z hz => hCyb z hz.1 hz.2)
          (fun z hz w hw => hCt z hz.1 hz.2 w hw.1 hw.2)
      have hK0 : 0 ≤ C * (2 * r) + Cx + Cy := by nlinarith
      obtain ⟨H, hH1, hH2, hH3⟩ := extend_from_dense_lip hK0 hdense_S hlip
      refine ⟨H, hH1, hH2, ?_⟩
      rw [Metric.continuousOn_iff]
      intro z hz ε hε
      refine ⟨ε / ((C * (2 * r) + Cx + Cy) + 1), by positivity, fun w hw hdist => ?_⟩
      rw [Real.dist_eq]
      calc |H w - H z| ≤ (C * (2 * r) + Cx + Cy) * dist z w := hH3 z hz w hw
        _ = (C * (2 * r) + Cx + Cy) * dist w z := by rw [dist_comm]
        _ ≤ ((C * (2 * r) + Cx + Cy) + 1) * dist w z := by nlinarith [dist_nonneg (x := w) (y := z)]
        _ < ((C * (2 * r) + Cx + Cy) + 1) * (ε / ((C * (2 * r) + Cx + Cy) + 1)) :=
            mul_lt_mul_of_pos_left hdist (by linarith)
        _ = ε := by field_simp
    choose G hG_tend hG_eq hG_cont using hex_G
    have hG_fderiv : ∀ d, ∀ z ∈ v,
        HasFDerivAt (G d) (linFromPartials (G (false :: d) z) (G (true :: d) z)) z := by
      intro d z hz
      obtain ⟨C, hC0, _, hCt⟩ := hbounds d
      have htay_v := pass_taylor_to_dense hdense_S (hG_tend d) (hG_tend (false :: d)) (hG_tend (true :: d))
        (fun a ha b hb => hCt a ha.1 ha.2 b hb.1 hb.2)
      exact hasFDerivAt_of_quad_taylor hv_open hz hC0 (fun w hw => htay_v z hz w hw)
    have hG_smooth : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (G []) v := by
      rw [contDiffOn_infty]
      intro n
      exact contDiffOn_nat_of_family hv_open G hG_cont hG_fderiv n []
    refine ⟨v, G [], hv_open, hpv, hr_sub, hG_smooth, ?_⟩
    intro z hzv hzr
    exact hG_eq [] z ⟨hzv, hzr⟩ hzv
