import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnArgmin
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathScore

/-! # A score program for bounded minimization

Package the parameters of the path score into one term.
Canonicalization preserves this score because it respects
matrix equality. For positive M it dominates height. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalColumnHeight (subst_height)
open RationalColumnSearch (regular canon_integer canon_eq subst_value)
open RationalIntegralBlocks (integerRect subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d M t X Y e : PTm n}

def inputs (G d M t : PTm n) := pairT (pairT G d) (pairT M t)

def program : PTm 2 :=
  score (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

ipra_subst inputs [subst_pairT]

theorem program_at (G d M t X : PTm n) :
    Γ ⊢[PRAAx] inst2 program X (inputs G d M t) ≐ score G d M t X := by
  ipra_eval [program,inputs,subst_score]

theorem program_regular (t : PTm n) (ig : Γ ⊢[PRAAx] integerRect G d d)
    (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] regular program d (inputs G d M t) := by
  unfold regular
  ipra_enter [ix] with [ig,hm] using
    [subst_integerRect,subst_value,subst_inputs,subst_inst2,subst_height]
  have h := (score_gauge (Syn.shift M) (Syn.shift t) ig).congr (canon_integer ix) ix (canon_eq _ _)
  refine .andI ?_ (le_congr (.eqRefl _) (program_at _ _ _ _ _).eqSymm (height_le_score _ _ _ _ hm))
  exact (program_at _ _ _ _ _).eqTrans (h.eqTrans (program_at _ _ _ _ _).eqSymm)

#print axioms subst_inputs
#print axioms program_at
#print axioms program_regular

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
