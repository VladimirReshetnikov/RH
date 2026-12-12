import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeNormalize

/-! Lower bounds on a tail of the decreasing conjugate valuations.
The same last entry works for every coefficient, including when
several lowest valuations coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PolynomialBisection (zle_scale_cancel)
open Products (fact)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open TerminalNewtonEnvelope (estimates ordinate tail point subst_estimates)
open TerminalNewtonPrefix (sorted subst_sorted subst_val subst_sum subst_zle)
open TerminalNewtonFactors (Table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def fromRight (V : ZB) (m y j k : PTm n) :=
  le j k ⟶ zle (ZT.ofNat (monus k j)*V.val (pred m) y) (V.sum k y - V.sum j y)

ipra_subst fromRight [subst_zle,subst_val,subst_sum]

private theorem empty (V : ZB) (m y j k : PTm n) (h : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus k j)*V.val (pred m) y) (V.sum k y - V.sum j y) := by
  ipra_rw [h,monus_self k] using [subst_zle,subst_sum,subst_val]
  change Γ ⊢[PRAAx] zle (ZT.ofNat zero*V.val (pred m) y) (V.sum k y-V.sum k y)
  ipra_zle 0

private theorem next (V : ZB) (m y j k : PTm n) (hj : Γ ⊢[PRAAx] le j k)
    (a : Γ ⊢[PRAAx] zle (V.val (pred m) y) (V.val k y))
    (b : Γ ⊢[PRAAx] zle (ZT.ofNat (monus k j)*V.val (pred m) y) (V.sum k y-V.sum j y)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus (succ k) j)*V.val (pred m) y) (V.sum (succ k) y-V.sum j y) := by
  ipra_zle [ZB.toZ_sum_succ] zsl b + zsl a with
    -ZT.toZ Γ (V.val (pred m) y)*natEq (Common.monus_succ_of_le hj)

theorem tail_minimum (V : ZB) (m y j k : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j k)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus k j)*V.val (pred m) y) (V.sum k y-V.sum j y) := by
  suffices h : Γ ⊢[PRAAx] fromRight V m y j k from h.impE hj
  ipra_induct_upto k (by exact ⟨trivial,trivial⟩) using [subst_fromRight]
  · exact .impI (empty _ _ _ _ _ (le_antisymm Prf.hyp0 (zero_le _)))
  · ipra_step [ih,hi] with [ord,hk] using [subst_fromRight,subst_sorted]
    ipra_scope i sh Δ shifting [m,y,j]
    refine .impI ?_
    have hl : (le j' (succ i) :: Δ) ⊢[PRAAx] le j' (succ i) := Prf.hyp0
    have a : (le j' (succ i) :: Δ) ⊢[PRAAx] lt i m' := (le_trans hi hk).wk
    ipra_cases (lt_or_le i j') as [last,more] with [hl,a]
    · exact empty _ _ _ _ _ (le_antisymm hl last)
    · have hm := Common.pos_of_one_le (le_trans (Common.one_le_succ _) a)
      have hi' : (le j' i :: le j' (succ i) :: Δ) ⊢[PRAAx] le i (pred m') := by
        ipra_le sl a with natEq hm
      have hm' := Common.pred_lt hm
      exact next V m' y' j' i more
        (TerminalNewtonPrefix.compare V m' y' i (pred m') ord.wk.wk hi' hm') (ih.wk.wk.impE more)

#print axioms tail_minimum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope
