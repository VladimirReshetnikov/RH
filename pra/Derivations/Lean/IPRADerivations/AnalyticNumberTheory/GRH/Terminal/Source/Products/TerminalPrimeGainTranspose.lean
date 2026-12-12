import IPRADerivations.Core.Fubini
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumLemmas

/-! Exchange the finite prime and place sums when each prime row has
a separate parameter record and scalar logarithm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeGainTranspose

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (f data w : PTm 2) : PTm 3 :=
  inst2 f (var 1) (inst2 data (var 0) (var 2))*inst2 w (var 0) (var 2)

theorem entry (f data w : PTm 2) (p j y : PTm n) :
    inst3 (matrix f data w) p j y = inst2 f j (inst2 data p y)*inst2 w p y := by
  simp only [matrix,inst3,PTm.subst_mul,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem row_sum (f data w : PTm 2) (p Q y : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (matrix f data w)) p (pairT Q y) ≐
      inst2 w p y*ap2 (sumF f) Q (inst2 data p y) := by
  refine (oB_at (matrix f data w) p Q y).eqTrans ?_
  refine sum_scale_bounded (rowB (matrix f data w)) f Q (inst2 w p y) (inst2 data p y) (pairT p y) ?_
  ipra_enter [_inside]
  rw [inst2_rowB,entry]
  let Δ := lt (var 0) (Syn.shift Q)::Γ.map Fm.shift
  have pRead := fst_pair (Γ := Δ) (Syn.shift p) (Syn.shift y)
  have yRead := snd_pair (Γ := Δ) (Syn.shift p) (Syn.shift y)
  exact (mul_comm _ _).eqTrans
    (congrMul (congrInst2 w pRead yRead)
      (congrInst2 f (.eqRefl (var 0)) (congrInst2 data pRead yRead)))

/-- Read the place-first representation of the weighted prime sum. -/
def placeFirst (f data w : PTm 2) (N Q y : PTm n) :=
  ap2 (sumF (pB (matrix f data w))) Q (pairT N y)

theorem exchange (f data w : PTm 2) (N Q y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (matrix f data w))) N (pairT Q y) ≐ placeFirst f data w N Q y :=
  fubini (matrix f data w) N Q y

#print axioms row_sum
#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeGainTranspose
