import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Synthetic
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGaugeProduct

/-!
# Lower bounds for matrix Horner evaluation in a lattice gauge

If v(A) ≥ ρ and G ≤ v(Xᵢ)+iρ for all coefficients of X, then
G ≤ v(X(A)). Only the node A has to commute with the filtration
operator W. The slope ρ can be any extended rational value.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Polynomials.Valuations
open RationalCyclicAction (commutes subst_commutes)
open RationalLatticeDivisibility (gauge subst_gauge valid subst_valid gauge_measured zero_inf gauge_horner)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p W m d X N A G R t j u v w z : PTm n}

def lower (p W m d X N G R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    valLE (Syn.shift G) (valAdd (gauge (Syn.shift p) (Syn.shift W) (Syn.shift m) (Syn.shift d)
      (entry (Syn.shift X) (var 0))) (valNatMul (var 0) (Syn.shift R))))
ipra_subst lower [subst_valLE,subst_valAdd,subst_gauge,subst_entry,subst_valNatMul,Syn.subst_shift,Syn.shift_subst]

theorem lower_at (b : Γ ⊢[PRAAx] lower p W m d X N G R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] valLE G (valAdd (gauge p W m d (entry X j)) (valNatMul j R)) := by
  ipra_specialize b at j as e with [hj] using
    [lower,subst_valLE,subst_valAdd,subst_gauge,subst_entry,subst_valNatMul]
  exact e

private theorem advance_value (vA : Γ ⊢[PRAAx] valLE R w)
    (a : Γ ⊢[PRAAx] valLE G (valAdd u (valNatMul j R)))
    (b : Γ ⊢[PRAAx] valLE G (valAdd v (valNatMul (succ j) R)))
    (c : Γ ⊢[PRAAx] valLE (valMin u (valAdd v w)) z) :
    Γ ⊢[PRAAx] valLE G (valAdd z (valNatMul j R)) := by
  refine valLE_trans (valLE_min a ?_) (valLE_trans (valMin_add_right _ _ _).andE₂
    (valAdd_mono c (valLE_refl _)))
  refine valLE_trans b (valLE_trans (valAdd_mono (valLE_refl _) ?_) (valAdd_assoc _ _ _).andE₂)
  exact valLE_trans (valNatMul_succ _ _).andE₁
    (valLE_trans (valAdd_comm _ _).andE₁ (valAdd_mono vA (valLE_refl _)))

private def partialBound (p W m d X N A G R t : PTm n) :=
  valLE G (valAdd (gauge p W m d (point m N X A t)) (valNatMul (monus N t) R))
ipra_subst partialBound [subst_valLE,subst_valAdd,subst_gauge,subst_point,subst_valNatMul]

private theorem advance_point (s : Γ ⊢[PRAAx] valid p W m d)
    (c : Γ ⊢[PRAAx] commutes A W m) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (x : Γ ⊢[PRAAx] integral input p m N X) (b : Γ ⊢[PRAAx] lower p W m d X N G R)
    (vA : Γ ⊢[PRAAx] valLE R (gauge p W m d A)) (ht : Γ ⊢[PRAAx] lt t N)
    (ih : Γ ⊢[PRAAx] partialBound p W m d X N A G R t) :
    Γ ⊢[PRAAx] partialBound p W m d X N A G R (succ t) := by
  have hN := le_trans (Common.one_le_succ _) ht
  have hj := Common.monus_succ_lt _ _ ht
  have z := integral_at x hj
  ipra_rw [input_at] at z using [subst_integralRect]
  unfold partialBound at ih ⊢
  ipra_rw [Common.monus_succ_of_lt ht] at ih using [subst_valLE,subst_valAdd,subst_valNatMul]
  ipra_rw [point_step m X A t hN,← monus_succ N t] using
    [subst_valLE,subst_valAdd,subst_gauge,RationalBlockTriangular.subst_matAdd,subst_entry]
  exact advance_value vA (lower_at b hj) ih
    (gauge_horner s c (point_integral _ s.andE₁ hN a x) a z)

private theorem partial_point (k : PTm n) (s : Γ ⊢[PRAAx] valid p W m d)
    (hN : Γ ⊢[PRAAx] le one N) (c : Γ ⊢[PRAAx] commutes A W m)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (x : Γ ⊢[PRAAx] integral input p m N X)
    (b : Γ ⊢[PRAAx] lower p W m d X N G R) (vA : Γ ⊢[PRAAx] valLE R (gauge p W m d A)) :
    Γ ⊢[PRAAx] le k N ⟶ partialBound p W m d X N A G R k := by
  ipra_induct k (⟨le_QF _ _,valLE_QF _ _⟩) using [subst_partialBound]
  · have e := zero_inf s (gauge_measured s (point_integral zero s.andE₁ hN a x)) (point_zero _ _ _ hN)
    exact .impI (valLE_inf_right _ (valAdd_inf_left _ e.wk))
  · ipra_step [ih] with [s,c,a,x,b,vA] using [subst_partialBound,subst_valid,subst_commutes,
      subst_integralRect,subst_integral,subst_lower,subst_valLE,subst_gauge]
    exact .impI (advance_point s.wk c.wk a.wk x.wk b.wk vA.wk Prf.hyp0 (ih.wk.impE (le_of_lt Prf.hyp0)))

theorem point_lower (s : Γ ⊢[PRAAx] valid p W m d)
    (hN : Γ ⊢[PRAAx] le one N) (c : Γ ⊢[PRAAx] commutes A W m)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (x : Γ ⊢[PRAAx] integral input p m N X)
    (b : Γ ⊢[PRAAx] lower p W m d X N G R) (vA : Γ ⊢[PRAAx] valLE R (gauge p W m d A)) :
    Γ ⊢[PRAAx] valLE G (gauge p W m d (point m N X A N)) := by
  have l := (partial_point N s hN c a x b vA).impE (le_refl _)
  unfold partialBound at l
  ipra_rw [monus_self,valNatMul_zero] at l using [subst_valLE,subst_valAdd,subst_valNatMul]
  exact valLE_trans l (valAdd_zero_right _).andE₁

#print axioms point_lower

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
