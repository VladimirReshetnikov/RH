import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateEmbedding

/-! # Equal copies specified by entries of an indexed matrix -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm 2} {A L h R z a b i j : PTm n}

def repeatedCell (p : PTm 2) (A L R z a b i j : PTm n) :=
  let x := cell A (inst2 p (a*R+i) z) (inst2 p (b*R+j) z)
  (i ≐ j ⟶ rationalEq x (cell L a b)) ⋏ (neg (i ≐ j) ⟶ rationalEq x scalarZero)

def repeatedRow (p : PTm 2) (A L R z a b i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶ repeatedCell p (Syn.shift A) (Syn.shift L) (Syn.shift R)
    (Syn.shift z) (Syn.shift a) (Syn.shift b) (Syn.shift i) (var 0))

def repeatedPair (p : PTm 2) (A L R z a b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶ repeatedRow p (Syn.shift A) (Syn.shift L) (Syn.shift R)
    (Syn.shift z) (Syn.shift a) (Syn.shift b) (var 0))

def repeatedFrom (p : PTm 2) (A L h R z a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ repeatedPair p (Syn.shift A) (Syn.shift L) (Syn.shift R)
    (Syn.shift z) (Syn.shift a) (var 0))

def repeatedEntries (p : PTm 2) (A L h R z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ repeatedFrom p (Syn.shift A) (Syn.shift L) (Syn.shift h)
    (Syn.shift R) (Syn.shift z) (var 0))

ipra_subst repeatedCell [neg,subst_rationalEq,subst_scalarZero,subst_cell,subst_inst2]
ipra_subst repeatedRow [Syn.subst_shift,Syn.shift_subst,subst_repeatedCell]
ipra_subst repeatedPair [Syn.subst_shift,Syn.shift_subst,subst_repeatedRow]
ipra_subst repeatedFrom [Syn.subst_shift,Syn.shift_subst,subst_repeatedPair]
ipra_subst repeatedEntries [Syn.subst_shift,Syn.shift_subst,subst_repeatedFrom]

theorem repeated_at (e : Γ ⊢[PRAAx] repeatedEntries p A L h R z)
    (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b h)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] repeatedCell p A L R z a b i j := by
  have f : Γ ⊢[PRAAx] repeatedFrom p A L h R z a := by
    ipra_elim e at a with [ha] using [repeatedEntries,subst_repeatedFrom]
  have g : Γ ⊢[PRAAx] repeatedPair p A L R z a b := by
    ipra_elim f at b with [hb] using [repeatedFrom,subst_repeatedPair]
  have u : Γ ⊢[PRAAx] repeatedRow p A L R z a b i := by
    ipra_elim g at i with [hi] using [repeatedPair,subst_repeatedRow]
  ipra_elim u at j with [hj] using [repeatedRow,subst_repeatedCell]

#print axioms repeated_at

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
