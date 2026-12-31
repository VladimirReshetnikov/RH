import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerPrincipal
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitAction

/-! # The cyclotomic split test over the prime powers of a modulus

The local power searches need not return the same exponent. The
exponent computed at K works at every divisor where any power
succeeds. This supplies a single power for the converse. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
  (splitBit differentBit split_iff rank subst_rank applyDifferent differentArgs subst_differentMatrix)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
  (passes leftRow rightRow args subst_args returnExponent subst_returnExponent return_column return_column_above)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine (l m a b c : Fm PTm (n+1))
    (u : m :: Γ.map Fm.shift ⊢[PRAAx] Fm.iff (a ⋏ b) c) :
    Γ ⊢[PRAAx] Fm.iff (Fm.all (l ⟶ m ⟶ a) ⋏ Fm.all (l ⟶ m ⟶ b)) (Fm.all (l ⟶ m ⟶ c)) := by
  have e := Prf.impI u
  refine .iffI ?_ ?_
  · ipra_enter_only [h]
    exact .allImpI (.impI ((e.wk.wk.wk.impE Prf.hyp0).iffMp
      (.andI (h.andE₁.allImpOpen.wk.impE Prf.hyp0) (h.andE₂.allImpOpen.wk.impE Prf.hyp0))))
  · ipra_enter_only [h]
    exact .andI
      (.allImpI (.impI ((e.wk.wk.wk.impE Prf.hyp0).iffMpr (h.allImpOpen.wk.impE Prf.hyp0)).andE₁))
      (.allImpI (.impI ((e.wk.wk.wk.impE Prf.hyp0).iffMpr (h.allImpOpen.wk.impE Prf.hyp0)).andE₂))

theorem at_divisor (f g : ZB) (k T K D x : PTm n) (η : QT n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] le one D) (hv : Γ ⊢[PRAAx] dvd D K) :
    Γ ⊢[PRAAx] Fm.iff
      (passes f g T D (rank k) x η.re η.im (returnExponent T K) ⋏ le one (differentBit f g k T D x η))
      (le one (splitBit f g k T D x η)) := by
  refine Prf.iffTrans (.iffAnd ?_ (.iffRefl _)) (split_iff f g k T D x η hd).iffSymm
  exact .iffI
    (.impI (return_column f g T D (rank k) x (returnExponent T K) η hd.wk Prf.hyp0))
    (.impI (return_column_above f g T K D (rank k) x (returnExponent T D) η
      hk.wk hd.wk hv.wk Prf.hyp0))

theorem split_parts (f g : ZB) (k T K x : PTm n) (η : QT n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (le one (splitBit f g k T K x η))
      (Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
        le one (splitBit f g (Syn.shift k) (Syn.shift T)
          (primePart (var 0) (Syn.shift K)) (Syn.shift x) (liftQ η)))) := by
  have a := principal_parts (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one)
    η K (rank k) (args T (returnExponent T K) x) hk
  have b := principal_parts (applyDifferent f) (applyDifferent g) (-ZT.ofNat T) (ZT.ofNat one)
    η K (rank k) (differentArgs k x) hk
  refine ((split_iff f g k T K x η hk).iffTrans (.iffAnd a b)).iffTrans ?_
  simp only [Syn.shift,subst_args,subst_returnExponent,subst_rank,differentArgs,subst_differentMatrix,
    ZB.subst_actionArgs,liftZ,ZT.subst_neg,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
  refine combine _ _ _ _ _ ?_
  ipra_branch hp
  exact at_divisor f g (Syn.shift k) (Syn.shift T) (Syn.shift K) (primePart (var 0) (Syn.shift K))
    (Syn.shift x) (liftQ η) (Order.shift_one_le hk).wk (part_positive _ _ hp) (part_dvd _ _)

#print axioms at_divisor
#print axioms split_parts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
