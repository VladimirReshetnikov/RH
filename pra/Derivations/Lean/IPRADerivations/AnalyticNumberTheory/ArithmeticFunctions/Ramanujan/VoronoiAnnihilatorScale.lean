import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMomentAnnihilator

/-! # Divisibility of the uniform annihilator by each image scale -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open VoronoiFactors (A multiplier subst_multiplier multiplier_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imageScale (N p e : PTm n) := two * monus (pw (multiplier N p) e) one
ipra_subst imageScale [pw,subst_ap2,subst_multiplier]

theorem image_scale_dvd (N p e : PTm n) :
    Γ ⊢[PRAAx] dvd (imageScale N p e) (annihilator N e) := by
  have even : Γ ⊢[PRAAx] dvd two (num 8) :=
    dvd_of_multiple (k := num 4) (by ipra_ring)
  have part : Γ ⊢[PRAAx] dvd (monus (pw (multiplier N p) e) one) (A (multiplier N p) e) :=
    dvd_mul_all _ (dvd_refl _)
  exact dvd_mul_all _ (dvd_mul_pair even (dvd_trans_all part (multiplier_dvd N p e)))

#print axioms subst_imageScale
#print axioms image_scale_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
