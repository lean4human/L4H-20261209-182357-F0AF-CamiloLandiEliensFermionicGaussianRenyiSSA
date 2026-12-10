import Mathlib

open scoped BigOperators

def FermionicGaussianRenyi.hermitianMatrix {ι : Type*} (Γ : Matrix ι ι ℝ) :
    Matrix ι ι ℂ :=
  Complex.I • Γ.map Complex.ofReal

open scoped ComplexOrder in
/-- The real skew covariance and its positive semidefinite physicality matrix. -/
def FermionicGaussianRenyi.physicalCovariance {n : ℕ}
    (Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) : Prop :=
  Γ.transpose = -Γ ∧
    ((1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) -
      FermionicGaussianRenyi.hermitianMatrix Γ).PosSemidef

/-- The principal submatrix retains both Majorana coordinates of each selected mode. -/
def FermionicGaussianRenyi.reducedCovariance {n : ℕ}
    (Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (X : Finset (Fin n)) :
    Matrix {p : Fin n × Fin 2 // p.1 ∈ X} {p : Fin n × Fin 2 // p.1 ∈ X} ℝ :=
  Γ.submatrix
    (fun p : {j : Fin n × Fin 2 // j.1 ∈ X} => p.val)
    (fun p : {j : Fin n × Fin 2 // j.1 ∈ X} => p.val)

/-- The binary Rényi entropy with its rank and von Neumann values at zero and one. -/
noncomputable def FermionicGaussianRenyi.modeEntropy (α t : ℝ) : ℝ := by
  classical
  let p := (1 + t) / 2
  let q := (1 - t) / 2
  exact
    if α = 0 then
      if |t| < 1 then Real.log 2 else 0
    else if α = 1 then
      -(p * Real.log p + q * Real.log q)
    else
      Real.log (p ^ α + q ^ α) / (1 - α)

/-- Each pair of signed covariance eigenvalues contributes one mode entropy. -/
noncomputable def FermionicGaussianRenyi.entropy {ι : Type*}
    [Fintype ι] [DecidableEq ι] (α : ℝ) (Γ : Matrix ι ι ℝ) : ℝ := by
  classical
  exact
    if h : (FermionicGaussianRenyi.hermitianMatrix Γ).IsHermitian then
      (1 / 2 : ℝ) * ∑ j, FermionicGaussianRenyi.modeEntropy α (h.eigenvalues j)
    else 0

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ),
    FermionicGaussianRenyi.physicalCovariance Γ →
      ∀ A B C : Finset (Fin n),
        Disjoint A B → Disjoint A C → Disjoint B C →
          ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
            let S := fun X : Finset (Fin n) =>
              FermionicGaussianRenyi.entropy α (FermionicGaussianRenyi.reducedCovariance Γ X)
            S (A ∪ B) + S (B ∪ C) ≥ S (A ∪ B ∪ C) + S B
