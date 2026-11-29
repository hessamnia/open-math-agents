import FormalConjectures.OEIS.«105751»

open Finset OeisA105751

theorem OMA.solution : type_of% @OeisA105751.prime_divides_some_term := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact ⟨4, by rw [a_4]; norm_num⟩
  let g : ℕ → GaussianInt := fun k => ⟨1, k⟩
  have ha : ∀ n, a n = (∏ k ∈ range (n + 1), g k).im := fun n => by
    have h : (∏ k ∈ range (n + 1), (1 + (k : ℂ) * Complex.I)) =
        GaussianInt.toComplex (∏ k ∈ range (n + 1), g k) := by
      rw [map_prod]; refine prod_congr rfl fun k _ => ?_
      rw [GaussianInt.toComplex_def']; push_cast; ring
    simp only [a]; rw [h, ← GaussianInt.intCast_im, Int.floor_intCast]
  set Z : GaussianInt := ∏ k ∈ range p, g k with e
  have hp' : (p : ℤ) ∣ Z.im := by
    rw [e, hm, prod_range_succ', two_mul, prod_range_add,
      ← prod_range_reflect (fun k => g (m + k + 1)) m, ← prod_mul_distrib,
      show g 0 = 1 by ext <;> simp [g], mul_one]
    exact prod_induction (s := range m) (fun k => g (k + 1) * g (m + (m - 1 - k) + 1)) (fun z : GaussianInt => ((m + m + 1 : ℕ) : ℤ) ∣ z.im)
      (fun x y hx hy => by rw [Zsqrtd.im_mul]; exact dvd_add (hy.mul_left _) (hx.mul_right _))
      (by simp) fun k hk => ⟨1, by rw [mem_range] at hk; simp [g]; omega⟩
  by_cases him : Z.im = 0
  · have hZ : Z ≠ 0 := prod_ne_zero_iff.2 fun k _ h => by simpa [g] using congrArg Zsqrtd.re h
    have hre : Z.re ≠ 0 := fun h => hZ (Zsqrtd.ext h him)
    have ha' : a p = Z.re * p := by
      rw [ha, prod_range_succ, ← e, Zsqrtd.im_mul, him]; simp [g]
    exact ⟨p, by simp [ha', hre, hp.ne_zero], by simp [ha']⟩
  · exact ⟨2 * m, by rw [ha, ← hm, ← e]; exact him, by rw [ha, ← hm, ← e]; exact hp'⟩
