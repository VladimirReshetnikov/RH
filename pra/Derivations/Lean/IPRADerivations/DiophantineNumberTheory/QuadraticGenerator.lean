import IPRADerivations.DiophantineNumberTheory.SignedEuclidean
import IPRADerivations.Core.Rec2Tactic

/-! # Multiplying by powers of a quadratic generator

In the basis 1, β with β² = β − T, multiplication by β sends
(a,b) to (−Tb,a+b). The recursion keeps both signed coefficients
in one state, with T and the initial state as fixed parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open SignedEuclidean (pack decode subst_pack subst_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def advance (T s : PTm n) :=
  let a := decode (fstT s)
  let b := decode (sndT s)
  pairT (pack (-(ZT.ofNat T * b))) (pack (a+b))

ipra_subst advance [subst_pack,subst_decode,ZT.subst_neg,ZT.subst_mul,ZT.subst_ofNat,ZT.subst_add]

private def evolve : PTm 3 := advance (fstT (var 2)) (var 1)

private def state (T i : PTm n) (a b : ZT n) :=
  ap2 (rec2 (sndT (var 0)) evolve) i (pairT T (pairT (pack a) (pack b)))

ipra_subst state [subst_ap2,subst_pack]

def left (T i : PTm n) (a b : ZT n) : ZT n := decode (fstT (state T i a b))
def right (T i : PTm n) (a b : ZT n) : ZT n := decode (sndT (state T i a b))

ipra_subst [left,right] [subst_decode,subst_state]

private theorem read {s : PTm n} {a b : ZT n}
    (h : Γ ⊢[PRAAx] s ≐ pairT (pack a) (pack b)) :
    Γ ⊢[PRAAx] ZT.eq (decode (fstT s)) a ⋏ ZT.eq (decode (sndT s)) b :=
  .andI (congrAdd h.fstE.fstE h.fstE.sndE.eqSymm)
    (congrAdd h.sndE.fstE h.sndE.sndE.eqSymm)

theorem initial (T : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (left T zero a b) a ⋏ ZT.eq (right T zero a b) b := by
  have h : Γ ⊢[PRAAx] state T zero a b ≐ pairT (pack a) (pack b) := by ipra_rec2
  exact read h

theorem step (T i : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (left T (succ i) a b) (-(ZT.ofNat T * right T i a b)) ⋏
      ZT.eq (right T (succ i) a b) (left T i a b + right T i a b) := by
  have h : Γ ⊢[PRAAx] state T (succ i) a b ≐ advance T (state T i a b) := by
    ipra_rec2 [evolve,subst_advance]
  exact read h

#print axioms subst_left
#print axioms subst_right
#print axioms initial
#print axioms step

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
