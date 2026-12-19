import Target

open Matrix
open scoped ComplexOrder

namespace FermionicGaussianRenyi

private theorem swap_entry {ι : Type*} {Γ : Matrix ι ι ℝ}
    (hskew : Γ.transpose = -Γ) (i j : ι) : Γ j i = -Γ i j :=
  congr_fun₂ hskew i j

theorem covariance_hermitian {ι : Type*} (Γ : Matrix ι ι ℝ)
    (hskew : Γ.transpose = -Γ) : (hermitianMatrix Γ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change star (Complex.I * (Γ j i : ℂ)) = Complex.I * (Γ i j : ℂ)
  rw [swap_entry hskew]
  simp [mul_comm]

private theorem covariance_transpose {ι : Type*} (Γ : Matrix ι ι ℝ)
    (hskew : Γ.transpose = -Γ) : (hermitianMatrix Γ).transpose = -hermitianMatrix Γ := by
  ext i j
  change Complex.I * (Γ j i : ℂ) = -(Complex.I * (Γ i j : ℂ))
  rw [swap_entry hskew, Complex.ofReal_neg, mul_neg]

theorem covariance_psd_pair {n : ℕ} {Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hΓ : physicalCovariance Γ) :
    (hermitianMatrix Γ).IsHermitian ∧
      (1 + hermitianMatrix Γ).PosSemidef ∧ (1 - hermitianMatrix Γ).PosSemidef := by
  refine ⟨covariance_hermitian Γ hΓ.1, ?_, hΓ.2⟩
  have h := hΓ.2.transpose
  rw [transpose_sub, transpose_one, covariance_transpose Γ hΓ.1, sub_neg_eq_add] at h
  exact h

theorem reduced_hermitian_matrix {n : ℕ}
    (Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (X : Finset (Fin n)) :
    hermitianMatrix (reducedCovariance Γ X) =
      (hermitianMatrix Γ).submatrix
        (fun p : {k : Fin n × Fin 2 // k.1 ∈ X} => p.val)
        (fun p : {k : Fin n × Fin 2 // k.1 ∈ X} => p.val) := rfl

theorem restricted_covariance_psd_pair {n : ℕ}
    {Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ} (hΓ : physicalCovariance Γ)
    (X : Finset (Fin n)) :
    (hermitianMatrix (reducedCovariance Γ X)).IsHermitian ∧
      (1 + hermitianMatrix (reducedCovariance Γ X)).PosSemidef ∧
      (1 - hermitianMatrix (reducedCovariance Γ X)).PosSemidef := by
  obtain ⟨hH,hplus,hminus⟩ := covariance_psd_pair hΓ
  let e : {k : Fin n × Fin 2 // k.1 ∈ X} → Fin n × Fin 2 := Subtype.val
  rw [reduced_hermitian_matrix]
  refine ⟨hH.submatrix e, ?_, ?_⟩
  · simpa only [Matrix.submatrix_add, Pi.add_apply, Matrix.submatrix_one e Subtype.val_injective]
      using hplus.submatrix e
  · simpa only [Matrix.submatrix_sub, Pi.sub_apply, Matrix.submatrix_one e Subtype.val_injective]
      using hminus.submatrix e

private theorem eigenvalue_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hplus : (1 + H).PosSemidef) (hminus : (1 - H).PosSemidef) (j : ι) :
    |hH.eigenvalues j| ≤ 1 := by
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hd : Uᴴ * H * U = diagonal (RCLike.ofReal ∘ hH.eigenvalues) :=
    by simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hp := hplus.conjTranspose_mul_mul_same U
  have hn := hminus.conjTranspose_mul_mul_same U
  rw [mul_add, mul_one, add_mul, hu, hd] at hp
  rw [mul_sub, mul_one, sub_mul, hu, hd] at hn
  have hpj := hp.diag_nonneg (i := j)
  have hnj := hn.diag_nonneg (i := j)
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at hpj hnj
  have hpR : 0 ≤ 1 + hH.eigenvalues j := by simpa using (Complex.nonneg_iff.mp hpj).1
  have hnR : 0 ≤ 1 - hH.eigenvalues j := by simpa using (Complex.nonneg_iff.mp hnj).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem covariance_bound {n : ℕ} {Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hΓ : physicalCovariance Γ) (X : Finset (Fin n))
    (hH : (hermitianMatrix (reducedCovariance Γ X)).IsHermitian)
    (j : {k : Fin n × Fin 2 // k.1 ∈ X}) :
    |hH.eigenvalues j| ≤ 1 := by
  obtain ⟨_, hplus, hminus⟩ := restricted_covariance_psd_pair hΓ X
  exact eigenvalue_abs_le_one hH hplus hminus j

end FermionicGaussianRenyi
