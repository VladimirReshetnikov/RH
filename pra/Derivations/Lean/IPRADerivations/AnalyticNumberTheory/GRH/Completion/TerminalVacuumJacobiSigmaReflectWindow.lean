import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectMode
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Both shifted halves of the Jacobi window are even together. Off a Euclidean cut, append one boundary sample before reflecting. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (qadd subst_qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open TerminalVacuumJacobiIndex (mode paired subst_mode)
open TerminalVacuumJacobiSummand (sample subst_sample)
open TerminalVacuumJacobiWindow (window body data body_at subst_data)
open TerminalVacuumJacobiSigmaReflectMode

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem exchange (a b c d x y : PTm n)
    (e : Γ ⊢[PRAAx] qadd a b ≐ qadd c d) :
    Γ ⊢[PRAAx] qadd (qadd a (qadd x b)) y ≐ qadd (qadd c (qadd y d)) x := by
  ipra_gauss_eq with [e]

theorem reflect_at (p q N c d K : PTm n) (a b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (bal : Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] window p q N c d K a b ≐ window p q N c d K (-a) (-b) := by
  unfold window
  ipra_qsum_congr [_hi] with [hN,bal] using [subst_data,ZT.subst_eq,
    subst_quotient,ZT.subst_add,ZT.subst_ofNat,ZT.subst_neg]
  ipra_scope j sh Δ
  let w := fun (r : ZT n) => r.subst (fun i => var i.succ)
  have f := sample_reflection (sh p) (sh q) (sh N) (sh c) (sh d) (w a) (w b) _ _ hN
    (reflection_at (sh N) j (w b) bal false)
  have g := sample_reflection (sh p) (sh q) (sh N) (sh c) (sh d) (w a) (w b) _ _ hN
    (reflection_at (sh N) j (w b) bal true)
  refine (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j _ _).eqTrans
    (Prf.eqTrans ?_ (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j _ _).eqSymm)
  exact (qadd_congr f g).eqTrans (GaussianReciprocalHorner.qadd_commutative _ _)

def extended (p q N c d K : PTm n) (a b : ZT n) :=
  qadd (window p q N c d K a b) (sample p q N c d a b (mode true N b K))

ipra_subst extended [window,subst_data,subst_sum,subst_sample,subst_mode,subst_qadd]

private theorem advance (p q N c d K : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] window p q N c d (succ K) a b ≐
      qadd (window p q N c d K a b) (paired p q N c d a b K) :=
  (GaussianRationalFiniteSum.sum_succ body K (data p q N c d a b)).eqTrans (qadd_congr (.eqRefl _) (body_at p q N c d K a b))

private theorem step (p q N c d K : PTm n) (a b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (bal : Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (-ZT.ofNat one))
    (ih : Γ ⊢[PRAAx] extended p q N c d K a b ≐ extended p q N c d K (-a) (-b)) :
    Γ ⊢[PRAAx] extended p q N c d (succ K) a b ≐ extended p q N c d (succ K) (-a) (-b) := by
  have f := sample_reflection p q N c d a b _ _ hN (reflection_off N K b bal false)
  have g := sample_reflection p q N c d a b _ _ hN (reflection_off N K b bal true)
  exact (qadd_congr (advance p q N c d K a b) g).eqTrans
    ((exchange _ _ _ _ _ _ ih).eqTrans
      (qadd_congr (advance p q N c d K (-a) (-b)).eqSymm f))

theorem reflect_off (p q N c d K : PTm n) (a b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (bal : Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (-ZT.ofNat one)) :
    Γ ⊢[PRAAx] extended p q N c d K a b ≐ extended p q N c d K (-a) (-b) := by
  ipra_induct K (trivial) using [subst_extended,ZT.subst_neg]
  · have f := sample_reflection p q N c d a b _ _ hN (reflection_center N b bal)
    exact qadd_congr ((GaussianRationalFiniteSum.sum_zero body _).eqTrans
      (GaussianRationalFiniteSum.sum_zero body _).eqSymm) f
  · ipra_step [ih] with [hN,bal] using [ZT.subst_eq,subst_quotient,ZT.subst_add,ZT.subst_neg,ZT.subst_ofNat]
    let w := fun (r : ZT n) => r.subst (fun i => var i.succ)
    exact step (Syn.shift p) (Syn.shift q) (Syn.shift N) (Syn.shift c) (Syn.shift d) (var 0)
      (w a) (w b) hN bal ih

#print axioms reflect_at
#print axioms reflect_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectWindow
