import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarOrder

/-! # Diagonal potential of a Jacobi pivot

For a Hermitian Gram block, a and b are the squared column lengths
and p is the real part of their pairing. A real rotation does not
change the imaginary part. Work entirely with the remaining three
rational coordinates and compare the squared pivots. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open RationalArgmin (rationalEq rationalLE)
open RationalArithmetic (add multiply)
open RationalDivision (positive subtract)
open RationalGaussianEmbedding (scalarOne)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b p c s e : PTm n}

def sq (x : PTm n) := multiply x x
def twice (x : PTm n) := add x x
def spread (a b : PTm n) := add (sq a) (sq b)
def energy (a b p : PTm n) := add (spread a b) (twice (sq p))
def pivot (h p c s : PTm n) :=
  subtract (multiply (subtract (sq c) (sq s)) p) (multiply (multiply c s) h)
def firstDiag (a b p c s : PTm n) :=
  add (add (multiply (sq c) a) (multiply (sq s) b)) (twice (multiply (multiply c s) p))
def secondDiag (a b p c s : PTm n) :=
  subtract (add (multiply (sq s) a) (multiply (sq c) b)) (twice (multiply (multiply c s) p))
def rotation (c s : PTm n) := rationalEq (spread c s) scalarOne
def shrinks (h p c s : PTm n) := rationalLE (sq (twice (pivot h p c s))) (sq p)

ipra_subst sq
ipra_subst twice
ipra_subst spread [subst_sq]
ipra_subst energy [subst_spread,subst_sq,subst_twice]
ipra_subst pivot [subst_sq]
ipra_subst firstDiag [subst_sq,subst_twice]
ipra_subst secondDiag [subst_sq,subst_twice]
ipra_subst rotation [subst_spread]
ipra_subst shrinks [subst_sq,subst_twice,subst_pivot]

theorem energy_scale (a b p c s : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (energy (firstDiag a b p c s) (secondDiag a b p c s) (pivot (subtract a b) p c s))
      (multiply (sq (spread c s)) (energy a b p)) := by
  apply derive
  ipra_scalar_norm [energy,spread,firstDiag,secondDiag,pivot,twice,sq]
  ring

theorem energy_preserved (a b p : PTm n) (rot : Γ ⊢[PRAAx] rotation c s) :
    Γ ⊢[PRAAx] rationalEq
      (energy (firstDiag a b p c s) (secondDiag a b p c s) (pivot (subtract a b) p c s))
      (energy a b p) := by
  apply derive
  rw [sound (energy_scale a b p c s)]
  simp only [sq,value_mul,sound rot,value_one,_root_.one_mul]

theorem spread_gain {u v q : PTm n}
    (same : Γ ⊢[PRAAx] rationalEq (energy u v q) (energy a b p))
    (small : Γ ⊢[PRAAx] rationalLE (sq (twice q)) (sq p)) :
    Γ ⊢[PRAAx] rationalLE (add (spread a b) (sq p)) (spread u v) := by
  have eq := sound same
  have le := nonnegDiff small
  apply deriveLE
  ipra_scalar_norm [energy,twice,sq] at eq le ⊢
  have gap := le.add ((square (value Γ q)).add (square (value Γ q)))
  convert gap using 1
  linear_combination eq

theorem spread_increment
    (rot : Γ ⊢[PRAAx] rotation c s) (small : Γ ⊢[PRAAx] shrinks (subtract a b) p c s)
    (large : Γ ⊢[PRAAx] positive (subtract (sq p) (sq e))) :
    Γ ⊢[PRAAx] positive (subtract
      (spread (firstDiag a b p c s) (secondDiag a b p c s)) (add (spread a b) (sq e))) := by
  have gain := nonnegDiff (spread_gain (energy_preserved a b p rot) small)
  have diff := pos large
  apply derivePos
  ipra_scalar_norm at gain diff ⊢
  convert diff.add gain using 1
  ring

#print axioms subst_sq
#print axioms subst_twice
#print axioms subst_spread
#print axioms subst_energy
#print axioms subst_pivot
#print axioms subst_firstDiag
#print axioms subst_secondDiag
#print axioms subst_rotation
#print axioms subst_shrinks
#print axioms energy_scale
#print axioms energy_preserved
#print axioms spread_gain
#print axioms spread_increment

end LeanProofs.IPRA.Analysis.RationalJacobi
