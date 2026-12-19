import RenyiCovariance
import D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA

open scoped BigOperators
open D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel (renyiFunction)
open D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA

namespace FermionicGaussianRenyi

private def majoranaIndices {n : ℕ} (X : Finset (Fin n)) : Finset (Fin n × Fin 2) :=
  X.product Finset.univ

private theorem mem_majoranaIndices {n : ℕ} {X : Finset (Fin n)} {p : Fin n × Fin 2} :
    p ∈ majoranaIndices X ↔ p.1 ∈ X := by
  simp [majoranaIndices]

private theorem majoranaIndices_union {n : ℕ} (X Y : Finset (Fin n)) :
    majoranaIndices (X ∪ Y) = majoranaIndices X ∪ majoranaIndices Y := by
  ext p
  simp only [Finset.mem_union, mem_majoranaIndices]

private theorem majoranaIndices_disjoint {n : ℕ} {X Y : Finset (Fin n)}
    (h : Disjoint X Y) : Disjoint (majoranaIndices X) (majoranaIndices Y) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact Finset.disjoint_left.mp h (mem_majoranaIndices.mp hp) (mem_majoranaIndices.mp hq)

private def majoranaIndexEquiv {n : ℕ} (X : Finset (Fin n)) :
    {p : Fin n × Fin 2 // p.1 ∈ X} ≃ ↥(majoranaIndices X) where
  toFun p := ⟨p.val, mem_majoranaIndices.mpr p.property⟩
  invFun p := ⟨p.val, mem_majoranaIndices.mp p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem modeEntropy_interior (α t : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    modeEntropy α t = renyiFunction α t := by
  simp [modeEntropy, renyiFunction, hα0.ne', hα1.ne]

private theorem entropy_eq_spectralEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    entropy α Γ = spectralEntropy α (hermitianMatrix Γ) := by
  simp only [entropy, spectralEntropy, modeEntropy_interior α _ hα0 hα1]

private theorem spectralEntropy_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (α : ℝ) :
    spectralEntropy α (Matrix.reindex e e H) = spectralEntropy α H := by
  have hR := hH.reindex e
  rw [spectralEntropy, spectralEntropy, dite_eq_left hR, dite_eq_left hH]
  have hs := congrArg (fun p : Polynomial ℂ => (p.roots.map fun z => renyiFunction α z.re).sum)
    (Matrix.charpoly_reindex e H)
  rw [hR.roots_charpoly_eq_eigenvalues, hH.roots_charpoly_eq_eigenvalues] at hs
  have hcast (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := rfl
  congr 1
  simpa only [Multiset.map_map, Function.comp_apply, hcast, Finset.sum] using hs

private theorem reduced_entropy_eq {n : ℕ} {Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hH : (hermitianMatrix Γ).IsHermitian) (X : Finset (Fin n))
    (Y : Finset (Fin n × Fin 2)) (hY : majoranaIndices X = Y)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    entropy α (reducedCovariance Γ X) =
      spectralEntropy α ((hermitianMatrix Γ).submatrix
        (Subtype.val : ↥Y → Fin n × Fin 2) Subtype.val) := by
  subst Y
  have hX : (hermitianMatrix (reducedCovariance Γ X)).IsHermitian :=
    hH.submatrix (fun p : {p : Fin n × Fin 2 // p.1 ∈ X} => p.val)
  rw [entropy_eq_spectralEntropy _ α hα0 hα1]
  exact (spectralEntropy_reindex (majoranaIndexEquiv X) hX α).symm

/-- Strong subadditivity for the frozen mode compressions at every order in the open interval. -/
theorem renyi_interior (n : ℕ) (Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hΓ : physicalCovariance Γ) (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let S := fun X : Finset (Fin n) => entropy α (reducedCovariance Γ X)
    S (A ∪ B) + S (B ∪ C) ≥ S (A ∪ B ∪ C) + S B := by
  have hH : IsContraction (hermitianMatrix Γ) := covariance_psd_pair hΓ
  have h := strong_subadditivity hH (majoranaIndices A) (majoranaIndices B) (majoranaIndices C)
    (majoranaIndices_disjoint hAB) (majoranaIndices_disjoint hAC) (majoranaIndices_disjoint hBC)
    hα0 hα1
  have hABC : majoranaIndices (A ∪ B ∪ C) =
      majoranaIndices A ∪ majoranaIndices B ∪ majoranaIndices C := by
    rw [majoranaIndices_union, majoranaIndices_union]
  dsimp only
  rw [reduced_entropy_eq hH.1 _ _ (majoranaIndices_union A B) α hα0 hα1,
    reduced_entropy_eq hH.1 _ _ (majoranaIndices_union B C) α hα0 hα1,
    reduced_entropy_eq hH.1 _ _ hABC α hα0 hα1,
    reduced_entropy_eq hH.1 B (majoranaIndices B) rfl α hα0 hα1]
  exact h

end FermionicGaussianRenyi
