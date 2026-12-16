import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantCut
import IPRADerivations.DiophantineNumberTheory.ProjectiveVectorUnique

/-! # Field dimensions of the three parts of a cut -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ProjectiveVectorUnique (mul_of_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h p k i m : PTm n}

theorem trace_dimensions (x : Cut n) (hh : Γ ⊢[PRAAx] le one h)
    (psize : Γ ⊢[PRAAx] x.p ≐ h*p) (size : Γ ⊢[PRAAx] k*h ≐ x.width+m)
    (rank : Γ ⊢[PRAAx] m ≐ h*i) :
    Γ ⊢[PRAAx] x.q ≐ h*monus (monus k i) p ⋏ k ≐ p+monus (monus k i) p+i := by
  have width := mul_of_add ((mul_comm h k).eqTrans (size.eqTrans
    ((add_comm x.width m).eqTrans (congrAdd rank (.eqRefl x.width)))))
  have qsize := mul_of_add (width.eqSymm.eqTrans (congrAdd psize (.eqRefl x.q)))
  refine .andI qsize (Common.mul_cancel_eq (Common.pos_of_one_le hh) ?_)
  exact (mul_comm h k).eqTrans (size.eqTrans
    ((congrAdd (congrAdd psize qsize) rank).eqTrans (by ipra_ring)))

#print axioms trace_dimensions

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
