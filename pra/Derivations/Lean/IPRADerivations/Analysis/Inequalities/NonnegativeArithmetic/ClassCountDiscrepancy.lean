import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.LatticeCountComparison

/-! # Comparing equal numbers of classes

Each class count comes from a sublattice, whose index can depend on
the class. Compare two groups of h classes with h times the same
full lattice count. A matching of individual classes is unnecessary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close close_trans close_symm)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

def classBlock (M : PRAModel) (x : M.V) (S : PTm 1 → PTm 1) (d v B J h V : PTm 1) : Prop :=
  partition M x h V (sublattice M x S d v B J)

variable {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1} {h d v A B J V W : PTm 1}

theorem classBlock.bound (block : classBlock M x S d v B J h V)
    (base : dilationError M x S d v A) (mono : increasing M x S) (hd : le one d ∈ theory M x) :
    close (h * (A+B+J)) V (h * S v) ∈ theory M x :=
  partition.bound block (fun _ part => part.bound base mono hd)

theorem classBlock.compare (left : classBlock M x S d v B J h V) (right : classBlock M x S d v B J h W)
    (base : dilationError M x S d v A) (mono : increasing M x S) (hd : le one d ∈ theory M x) :
    close (two * h * (A+B+J)) V W ∈ theory M x := by
  ipra_derive [l := left.bound base mono hd,r := right.bound base mono hd]
  exact CloseExtrema.close_mono (close_trans l (close_symm r)) (by ipra_le!)

#print axioms classBlock.bound
#print axioms classBlock.compare

end LeanProofs.IPRA.Analysis.LatticeCount
