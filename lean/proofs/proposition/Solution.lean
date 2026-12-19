-- trureturing-ref: 15bf71f93a0058651143c8fba8900e492c98cdc0
import Target
import RenyiInterior
import RenyiClosedInterval

theorem wishpool_solution : wishpool_target_prop := by
  intro n Γ hΓ A B C hAB hAC hBC α h0 h1
  exact FermionicGaussianRenyi.renyi_closed_of_interior hΓ A B C
    (FermionicGaussianRenyi.renyi_interior n Γ hΓ A B C hAB hAC hBC) α h0 h1
