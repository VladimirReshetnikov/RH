import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetResidue

/-! # Place residue words in blocks indexed by lattice labels

Read a word as an integral column, then pair its coset label
with the slot of its lift. Every key is in range and decoding
the column residues proves injectivity. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLatticeBox (readRect subst_readRect readRect_integer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d r s : PTm n}

def key : PTm 2 :=
  let A := fstT (var 1)
  let d := sndT (var 1)
  placed A d (readRect (weight A d) d one (var 0))

theorem key_at (A d r : PTm n) :
    Γ ⊢[PRAAx] inst2 key r (pairT A d) ≐ placed A d (readRect (weight A d) d one r) := by
  ipra_eval [key,subst_placed,subst_readRect,subst_weight]

theorem key_lt (r : PTm n) (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (inst2 key r (pairT A d)) (pw (weight A d) d) := by
  have ix := readRect_integer (Γ := Γ) (weight A d) d one r
  exact lt_congr (key_at _ _ _).eqSymm (.eqRefl _)
    (position_lt ia nz hd ix (lift_integer ia nz ix))

theorem key_injective (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] lt r (pw (weight A d) d)) (hs : Γ ⊢[PRAAx] lt s (pw (weight A d) d))
    (e : Γ ⊢[PRAAx] inst2 key r (pairT A d) ≐ inst2 key s (pairT A d)) :
    Γ ⊢[PRAAx] r ≐ s := by
  have eq := (key_at _ _ _).eqSymm.eqTrans (e.eqTrans (key_at _ _ _))
  have pair := placed_same ia nz hd (readRect_integer _ _ _ _) (readRect_integer _ _ _ _) eq
  exact (read_back nz hr).eqSymm.eqTrans (pair.eqTrans (read_back nz hs))

#print axioms key_at
#print axioms key_lt
#print axioms key_injective

end LeanProofs.IPRA.Analysis.RationalCosetCode
