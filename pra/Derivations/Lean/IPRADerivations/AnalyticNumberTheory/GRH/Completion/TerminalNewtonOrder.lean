import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonCriterion

/-! Consecutive occupied segments have weakly decreasing negative
slopes. This is the order of the p-adic valuations from the left
endpoint of the Newton polygon to the right. No condition is
imposed on entries after the path reaches the leading term. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonOrder

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_quotient)
open PolynomialBisection (zle_congr)
open Products (fact)
open RationalPrimeValuation (nonzero value)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalNewtonCriterion (interval value_at)
open TerminalNewtonGrid (vertices)
open TerminalNewtonPath (walk supporting)
open TerminalNewtonSecant (amount occupied)
open TerminalNewtonSum (width)
open TerminalNewtonTrace (slopes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem descending (P p m L i : PTm n)
    (h0 : Γ ⊢[PRAAx] nonzero (entry P zero)) (hm : Γ ⊢[PRAAx] nonzero (entry P m))
    (hL : Γ ⊢[PRAAx] le m L) (hi : Γ ⊢[PRAAx] lt (succ i) m)
    (ha : Γ ⊢[PRAAx] le one (monus (walk P p m (succ i)) (walk P p m i)))
    (hb : Γ ⊢[PRAAx] le one (monus (walk P p m (succ (succ i))) (walk P p m (succ i)))) :
    Γ ⊢[PRAAx] zle (amount P p L (walk P p m (succ i)) (walk P p m (succ (succ i))))
      (amount P p L (walk P p m i) (walk P p m (succ i))) := by
  have top := (TerminalNewtonPath.invariant P p m (succ (succ i)) hi h0 hm).andE₂
  have left := occupied ha (le_refl _)
  have right := occupied hb (le_refl _)
  have full := le_trans left (le_of_lt right)
  have sec := supporting P p m i _ top.andE₁ full top.andE₂
  have add : Γ ⊢[PRAAx] monus (walk P p m (succ (succ i))) (walk P p m i) ≐
      monus (walk P p m (succ i)) (walk P p m i) +
        monus (walk P p m (succ (succ i))) (walk P p m (succ i)) := by
    ipra_lc natEq (eq_add_of_le (le_of_lt right)) + natEq (eq_add_of_le (le_of_lt left)) -
      natEq (eq_add_of_le (le_of_lt full))
  have within := le_congr add (.eqRefl _)
    (le_trans (Common.monus_le_self _ _) (le_trans top.andE₁ hL))
  exact RationalSecantBounds.adjacent ha hb add
    (factorial_quotient _ _ ha (le_trans (le_add_right _ _) within)).eqSymm
    (factorial_quotient _ _ hb (le_trans (le_add_left _ _) within)).eqSymm sec

theorem at_grid (P L m : PTm 1) (p i x : PTm n)
    (h0 : Γ ⊢[PRAAx] nonzero (entry (scalarAt P x) zero))
    (hm : Γ ⊢[PRAAx] nonzero (entry (scalarAt P x) (scalarAt m x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt m x) (scalarAt L x))
    (hi : Γ ⊢[PRAAx] lt (succ i) (scalarAt m x))
    (ha : Γ ⊢[PRAAx] le one (inst2 (width (vertices P m)) i (pairT p x)))
    (hb : Γ ⊢[PRAAx] le one (inst2 (width (vertices P m)) (succ i) (pairT p x))) :
    Γ ⊢[PRAAx] zle ((slopes P L (vertices P m)).val (succ i) (pairT p x))
      ((slopes P L (vertices P m)).val i (pairT p x)) := by
  have h := descending _ p _ _ i h0 hm hL hi
    (le_congr (.eqRefl _) (interval P m p i x) ha)
    (le_congr (.eqRefl _) (interval P m p (succ i) x) hb)
  exact zle_congr (ZT.toZ_eq (value_at P L m p (succ i) x)).symm
    (ZT.toZ_eq (value_at P L m p i x)).symm h

#print axioms at_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonOrder
