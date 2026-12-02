import OMAStatements.S_mo_480717

/-!
Proof of MathOverflow 480717 (Hartman uniform distribution of means).

For `(i) → (ii)`, pull the finite sum and scalar `(N : ℂ)⁻¹` out of the
Bochner integral via linearity on the finite Borel measure `σ`, bound
`‖N⁻¹ ∑_{n < N} χ(g n)‖ ≤ 1`, and apply `tendsto_integral_of_dominated_convergence`.
For `(ii) → (i)`, specialize `σ` to `MeasureTheory.Measure.dirac χ` for each
nontrivial character `χ ≠ 1`.
-/

namespace OMA.P480717

open OMA.S_mo_480717
open MeasureTheory

private lemma hartman_iff (G : Type*) [CommGroup G] (g : ℕ → G) :
    let _ : TopologicalSpace (G →* Circle) := charTopSpace G
    let _ : MeasurableSpace (G →* Circle) := charMeasSpace G
    (∀ χ : G →* Circle, χ ≠ 1 →
      Filter.Tendsto
        (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (χ (g n) : ℂ))
        Filter.atTop (nhds 0)) ↔
    (∀ (σ : Measure (G →* Circle)) [IsFiniteMeasure σ],
      Filter.Tendsto
        (fun N : ℕ =>
          ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, ∫ χ : G →* Circle, (χ (g n) : ℂ) ∂σ)
        Filter.atTop (nhds ((σ {1}).toReal : ℂ))) := by
  let _ : TopologicalSpace (G →* Circle) := charTopSpace G
  let _ : MeasurableSpace (G →* Circle) := charMeasSpace G
  have _ : BorelSpace (G →* Circle) := ⟨rfl⟩
  have _ : T2Space (G →* Circle) := by
    refine T2Space.of_injective_continuous (f := fun (χ : G →* Circle) (x : G) => (χ x : ℂ)) ?_ ?_
    · intro χ₁ χ₂ h
      ext x
      exact congrFun h x
    · exact (continuous_induced_dom : Continuous (fun (χ : G →* Circle) (x : G) => (χ x : ℂ)))
  have h1meas : MeasurableSet ({1} : Set (G →* Circle)) := MeasurableSet.singleton 1
  have heval_cont : ∀ x : G, Continuous (fun χ : G →* Circle => (χ x : ℂ)) := fun x =>
    (continuous_apply x).comp
      (continuous_induced_dom : Continuous (fun (χ : G →* Circle) (y : G) => (χ y : ℂ)))
  have heval_int : ∀ (σ : Measure (G →* Circle)) [IsFiniteMeasure σ] (x : G),
      Integrable (fun χ : G →* Circle => (χ x : ℂ)) σ := by
    intro σ _ x
    refine Integrable.of_bound (heval_cont x).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun χ => by rw [Circle.norm_coe]
  constructor
  · intro hi σ _
    let F : ℕ → (G →* Circle) → ℂ :=
      fun N χ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (χ (g n) : ℂ)
    have hrewrite : ∀ N : ℕ,
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, ∫ χ : G →* Circle, (χ (g n) : ℂ) ∂σ =
          ∫ χ : G →* Circle, F N χ ∂σ := by
      intro N
      rw [← integral_finsetSum (Finset.range N) (fun n _ => heval_int σ (g n))]
      rw [← smul_eq_mul, ← integral_smul]
      rfl
    simp_rw [hrewrite]
    have hmeas : ∀ N : ℕ, AEStronglyMeasurable (F N) σ := by
      intro N
      refine Continuous.aestronglyMeasurable ?_
      exact continuous_const.mul
        (continuous_finsetSum (Finset.range N) fun n _ => heval_cont (g n))
    have hbound : ∀ N : ℕ, ∀ᵐ χ ∂σ, ‖F N χ‖ ≤ (1 : ℝ) := by
      intro N
      refine Filter.Eventually.of_forall fun χ => ?_
      by_cases hN : N = 0
      · subst hN
        simp [F]
      · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        dsimp only [F]
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc
          (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (χ (g n) : ℂ)‖
              ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(χ (g n) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ = (N : ℝ)⁻¹ * N := by simp [Circle.norm_coe]
          _ = 1 := inv_mul_cancel₀ hNpos.ne'
    have hlim : ∀ᵐ χ ∂σ,
        Filter.Tendsto (fun N => F N χ) Filter.atTop
          (nhds (Set.indicator {1} (fun _ => (1 : ℂ)) χ)) := by
      refine Filter.Eventually.of_forall fun χ => ?_
      by_cases hχ : χ = 1
      · subst hχ
        rw [Set.indicator_of_mem (Set.mem_singleton _)]
        refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [F]
        simp [inv_mul_cancel₀ hNc]
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hχ)]
        exact hi χ hχ
    have htend := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      hmeas (integrable_const (1 : ℝ)) hbound hlim
    have hind : (∫ χ : G →* Circle, Set.indicator {1} (fun _ => (1 : ℂ)) χ ∂σ) =
        ((σ {1}).toReal : ℂ) := by
      rw [integral_indicator h1meas, setIntegral_const, Measure.real_def, Complex.real_smul,
        mul_one]
    rwa [hind] at htend
  · intro hii χ hχ
    let σ : Measure (G →* Circle) := Measure.dirac χ
    have _ : IsFiniteMeasure σ := inferInstance
    have hdirac_eval : ∀ n : ℕ, ∫ η : G →* Circle, (η (g n) : ℂ) ∂σ = (χ (g n) : ℂ) := by
      intro n
      exact integral_dirac' _ χ (heval_cont (g n)).stronglyMeasurable
    have hdirac_one : ((σ {1}).toReal : ℂ) = 0 := by
      have hnot : χ ∉ ({1} : Set (G →* Circle)) := Set.mem_singleton_iff.not.mpr hχ
      dsimp only [σ]
      rw [Measure.dirac_apply' _ h1meas, Set.indicator_of_notMem hnot]
      simp
    have ht := hii σ
    simp_rw [hdirac_eval] at ht
    rwa [hdirac_one] at ht

end OMA.P480717

open OMA.P480717 OMA.S_mo_480717 in
theorem OMA.solution : type_of% @OMA.S_mo_480717.main :=
  fun G _ g => hartman_iff G g
