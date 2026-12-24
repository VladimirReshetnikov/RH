import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathJump
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInversePair
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitTransfer

/-! # Move an inverse pair across one jump

Use the two transition columns in opposite directions as the
new factors. Once the index has reached zero the state stays fixed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalIntegralBlocks (subst_integerRect)
open RationalIntegralRepresentation (subst_norm)
open RationalOrthogonalBasis (subst_vecZero)
open RationalStarAlgebraTraceForm (regRep)
open RationalColumnHeight (height subst_height)
open RationalColumnKey (transition subst_transition)
open RationalIntegralRepresentation (inversePair subst_inversePair orbit subst_orbit)
open RationalStarAlgebraTraceForm (algMul subst_algMul subst_regRep)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a z t I : PTm n}

def advance (E e d X Y z : PTm n) :=
  pairT (algMul E d (transition E e d X Y) (fstT z))
    (algMul E d (transition E e d Y X) (sndT z))

def move (E e d D a z i : PTm n) :=
  let G := regRep E d a
  let X := column G d e (succ (jump E e d D a i))
  let Y := column G d e i
  sel (eqb i zero) z (advance E e d X Y z)

def valid (E e d z : PTm n) := inversePair E e d (fstT z) (sndT z)

def size (E e d a z i : PTm n) :=
  height (orbit E d a (column (regRep E d a) d e i) (fstT z)) d

ipra_subst advance [subst_pairT,subst_algMul,subst_transition,subst_fstT,subst_sndT]
ipra_subst move [sel,subst_eqb,subst_advance,subst_column,subst_regRep,subst_jump]
ipra_subst valid [subst_inversePair,subst_fstT,subst_sndT]
ipra_subst size [subst_height,subst_orbit,subst_column,subst_regRep,subst_fstT]

theorem move_zero (E e d D a z : PTm n) :
    Γ ⊢[PRAAx] move E e d D a z zero ≐ z :=
  sel_one (eqb_of_eq (.eqRefl _))

theorem move_pos (E e d D a z : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    let G := regRep E d a
    let X := column G d e (succ (jump E e d D a i))
    Γ ⊢[PRAAx] move E e d D a z i ≐ advance E e d X (column G d e i) z :=
  sel_zero (eqb_of_ne (OrderTactics.ne_zero_of_one_le hi))

#print axioms subst_advance
#print axioms subst_move
#print axioms subst_valid
#print axioms subst_size
#print axioms move_zero
#print axioms move_pos

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
