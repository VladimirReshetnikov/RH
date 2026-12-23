import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitScore
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderDivides
import IPRADerivations.Core.EuclidLemma

/-! # Exact periods of unit orbits

Every reduced residue label is cancellable. A power of the multiplier
therefore fixes any given site precisely when its exponent is a multiple
of the order. The first period lists each site of the orbit once. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord order_dvd_of_pow)
open OrderDivides (pow_of_order_dvd)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D a s i j : PTm n}

theorem site_add (i j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd a D ≐ one) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] site D a (site D a s i) j ≐ site D a s (i+j) :=
  unit_action_compose hD hs (unit_action_of_coprime hD (coprime_pow_left cop i) hs)
    (rem_of_eq ((mul_comm _ _).eqTrans (pw_add a i j).eqSymm))

theorem order_dvd_of_site (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd a D ≐ one) (hs : Γ ⊢[PRAAx] lt s (phi D))
    (eq : Γ ⊢[PRAAx] site D a s i ≐ s) :
    Γ ⊢[PRAAx] dvd (ord a D) i := by
  have pos := Common.pos_of_one_le hD
  have act := unit_action_of_coprime hD (coprime_pow_left cop i) hs
  have hit := act.andE₂.eqSymm.eqTrans (entry_congr (.eqRefl (labels D)) eq)
  have small := (Division.div_mod_of_lt pos (below D s hs)).andE₂
  apply order_dvd_of_pow cop pos
  refine Gcd.rem_mul_cancel_of_coprime (Gcd.coprime_symm (unit_label D s hD hs)) ?_
  exact (rem_of_eq (mul_comm _ _)).eqTrans (hit.eqTrans (small.eqSymm.eqTrans
    (rem_of_eq (Common.mul_one_right _).eqSymm)))

theorem site_of_order_dvd (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd a D ≐ one) (hs : Γ ⊢[PRAAx] lt s (phi D))
    (hd : Γ ⊢[PRAAx] dvd (ord a D) i) :
    Γ ⊢[PRAAx] site D a s i ≐ s := by
  have pos := Common.pos_of_one_le hD
  have unit := pow_of_order_dvd cop pos hd
  have hit : Γ ⊢[PRAAx] rem (pw a i * label D s) D ≐ label D s :=
    (Division.rem_mul_congr_all unit (.eqRefl _)).eqTrans
      ((rem_of_eq (one_mul _)).eqTrans (Division.div_mod_of_lt pos (below D s hs)).andE₂)
  refine (unit_action_at D (pw a i) s hs).eqTrans ?_
  ipra_rw [hit] using [subst_unitRank]
  exact rank_label _ _ hD hs

theorem site_eq_self_iff (i : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd a D ≐ one) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] Fm.iff (site D a s i ≐ s) (dvd (ord a D) i) :=
  .iffI (.impI (order_dvd_of_site hD.wk cop.wk hs.wk Prf.hyp0))
    (.impI (site_of_order_dvd hD.wk cop.wk hs.wk Prf.hyp0))

private theorem ordered (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (ij : Γ ⊢[PRAAx] le i j)
    (hj : Γ ⊢[PRAAx] lt j (ord a D)) (eq : Γ ⊢[PRAAx] site D a s i ≐ site D a s j) :
    Γ ⊢[PRAAx] i ≐ j := by
  have visit := site_add i (monus j i) hD cop hs
  ipra_rw [← eq_add_of_le ij] at visit using [subst_site]
  have back := order_dvd_of_site hD cop (site_lt i hD cop hs) (visit.eqTrans eq.eqSymm)
  have small := lt_of_le_of_lt (Common.monus_le_self j i) hj
  have r := (Division.div_mod_of_lt (Common.succ_pos _) small).andE₂
  exact le_antisymm ij (r.eqSymm.eqTrans back)

theorem site_injective (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (hi : Γ ⊢[PRAAx] lt i (ord a D))
    (hj : Γ ⊢[PRAAx] lt j (ord a D)) (eq : Γ ⊢[PRAAx] site D a s i ≐ site D a s j) :
    Γ ⊢[PRAAx] i ≐ j :=
  .orE (le_total i j) (ordered hD.wk cop.wk hs.wk Prf.hyp0 hj.wk eq.wk)
    (ordered hD.wk cop.wk hs.wk Prf.hyp0 hi.wk eq.eqSymm.wk).eqSymm

theorem site_rem (i : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd a D ≐ one) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] site D a s (rem i (ord a D)) ≐ site D a s i := by
  have fixed := site_of_order_dvd hD cop hs (dvd_mul_all (quo i (ord a D)) (dvd_refl (ord a D)))
  have visit := site_add (ord a D * quo i (ord a D)) (rem i (ord a D)) hD cop hs
  ipra_rw [fixed,← div_mod_eq i (ord a D)] at visit using [subst_site]
  exact visit

#print axioms site_add
#print axioms order_dvd_of_site
#print axioms site_of_order_dvd
#print axioms site_eq_self_iff
#print axioms site_injective
#print axioms site_rem

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit
