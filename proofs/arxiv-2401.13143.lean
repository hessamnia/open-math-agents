import OMAStatements.S_arxiv_2401_13143
import Mathlib

open OMA.S_arxiv_2401_13143 Submodule in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_13143.main := by
  intro N n x
  have s {I J : Finset (Fin N)} (hJ : Resilient x J) (h : span ℝ (x '' I) = span ℝ (x '' J)) : I ⊆ J :=
    fun i hi => by_contra fun hiJ => hJ i hiJ (h ▸ subset_span ⟨i, hi, rfl⟩)
  refine Set.ncard_le_ncard_of_injOn _ (fun I _ => Set.mem_range_self I) fun I hI J hJ h => ?_
  have e : span ℝ (x '' I) = span ℝ (x '' J) := by
    simpa [intersectionSubspace, iInf_subtype', iInf_orthogonal, iSup_span, Set.iUnion_singleton_eq_range, Set.image_eq_range] using congrArg orthogonal h
  exact (s hJ e).antisymm (s hI e.symm)
