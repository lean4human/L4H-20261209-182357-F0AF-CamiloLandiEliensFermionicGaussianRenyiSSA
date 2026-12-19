import RenyiCovariance
import RenyiOrderEndpoints

open Filter Set
open scoped Topology BigOperators

namespace FermionicGaussianRenyi

private theorem entropy_tendsto_of_modes {n : ℕ}
    {Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hΓ : physicalCovariance Γ) (X : Finset (Fin n)) {α : ℝ} {l : Filter ℝ}
    (hlim : ∀ t : ℝ, |t| ≤ 1 →
      Tendsto (fun a => modeEntropy a t) l (𝓝 (modeEntropy α t))) :
    Tendsto (fun a => entropy a (reducedCovariance Γ X)) l
      (𝓝 (entropy α (reducedCovariance Γ X))) := by
  classical
  have hH := (restricted_covariance_psd_pair hΓ X).1
  have hsum := tendsto_finsetSum (s := Finset.univ)
    (fun i _ => hlim (hH.eigenvalues i) (covariance_bound hΓ X hH i))
  simpa only [entropy, dite_eq_left hH] using (tendsto_const_nhds (x := (1/2 : ℝ))).mul hsum

theorem renyi_closed_of_interior {n : ℕ} {Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hΓ : physicalCovariance Γ) (A B C : Finset (Fin n))
    (hInterior : ∀ α : ℝ, 0 < α → α < 1 →
      entropy α (reducedCovariance Γ (A ∪ B ∪ C)) + entropy α (reducedCovariance Γ B) ≤
      entropy α (reducedCovariance Γ (A ∪ B)) + entropy α (reducedCovariance Γ (B ∪ C)))
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    entropy α (reducedCovariance Γ (A ∪ B ∪ C)) + entropy α (reducedCovariance Γ B) ≤
    entropy α (reducedCovariance Γ (A ∪ B)) + entropy α (reducedCovariance Γ (B ∪ C)) := by
  rcases eq_or_lt_of_le h0 with rfl | h0
  · have hlim (X : Finset (Fin n)) := entropy_tendsto_of_modes hΓ X tendsto_modeEntropy_zero
    apply le_of_tendsto_of_tendsto ((hlim (A ∪ B ∪ C)).add (hlim B))
      ((hlim (A ∪ B)).add (hlim (B ∪ C)))
    have he0 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
    have he1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [he0,he1] with a ha0 ha1
    exact hInterior a ha0 ha1
  · rcases eq_or_lt_of_le h1 with rfl | h1
    · have hlim (X : Finset (Fin n)) := entropy_tendsto_of_modes hΓ X tendsto_modeEntropy_one
      apply le_of_tendsto_of_tendsto ((hlim (A ∪ B ∪ C)).add (hlim B))
        ((hlim (A ∪ B)).add (hlim (B ∪ C)))
      have he0 : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < a :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
      have he1 : ∀ᶠ a in 𝓝[<] (1 : ℝ), a < 1 := self_mem_nhdsWithin
      filter_upwards [he0,he1] with a ha0 ha1
      exact hInterior a ha0 ha1
    · exact hInterior α h0 h1

end FermionicGaussianRenyi
