import OMAStatements.S_mo_272053
import Mathlib

open Set MeasureTheory OMA.S_mo_272053
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_272053.main := by
  classical
  intro m k V C hV hC hCV J S φ hJ hS hφ hz h
  let A := amplitude V J S φ h
  have hex : ∀ z ∉ C, A z = 0 := fun z hc =>
    if hv : z ∈ V then by simp [A, amplitude, hv, hz z ⟨hv, hc⟩] else by simp [A, amplitude, hv]
  have hsupp : tsupport A ⊆ C :=
    closure_minimal (fun z hz' => by_contra fun hc => hz' (hex z hc)) hC.isClosed
  have hsm : ContDiff ℝ ∞ A := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hv : z ∈ V
    · refine ContDiffOn.contDiffAt (f := fun z => J z * Complex.exp (Complex.I * ↑(h * S z)) * φ z)
        ?_ (hV.mem_nhds hv) |>.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hV.mem_nhds hv) fun y hy => by simp [A, amplitude, hy])
      exact (hJ.mul ((contDiffOn_const.mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hS))).cexp)).mul hφ
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds fun hc => hv (hCV hc)) hex)
  refine ⟨hsm, hsupp, fun a b => ⟨?_, ?_⟩⟩
  · have hk : Continuous (kernel b h) := by unfold kernel; fun_prop
    exact ((hsm.continuous.comp (Continuous.prodMk_right a)).mul hk).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hC.image continuous_snd) fun p hp => by
        simp [hex (a,p) fun h => hp ⟨_, h, rfl⟩])
  · rw [show {p | (a,p) ∈ V} = Prod.mk a ⁻¹' V from rfl,
      ← integral_indicator (hV.measurableSet.preimage measurable_prodMk_left)]
    congr 1
    ext p
    by_cases hv : (a,p) ∈ V <;> simp [A, amplitude, Set.indicator, hv]
