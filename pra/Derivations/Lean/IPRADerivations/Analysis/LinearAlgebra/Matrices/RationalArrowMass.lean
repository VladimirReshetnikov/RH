import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalRowNormalization
import IPRADerivations.Combinatorics.FiniteBijection
import IPRADerivations.Core.OrderTactics

/-! # Transporting a count row by composing arrows

For each source l, composition with one chosen arrow matches the codes
counted by f(l,u) with the codes counted by f(l,v). The parameter z can
carry that arrow and its inverse. The two lists can have different bounds.
Their total masses agree, so one can use either mass to normalize a
rational value on the support of the first row. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteBijection (mapsAll retAll' subst_mapsAll subst_retAll'
  finite_bijection)
open LeanProofs.IPRA.Signum (sg)
open RationalArgmin (rationalEq)
open RationalDivision (divide divide_rationalEq_congr rationalEq_of_eq)
open RationalNaturalScaling (nat_nonzero)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f b P Q F G : PTm 2}
  {A C B D r j l u v z : PTm n}

/-- The two numbers count bounded predicates matched by mutually inverse maps. -/
def arrowMatch (P Q F G : PTm 2) (A C B D z : PTm n) :=
  (A ≐ ap2 (sumF (sg P)) B z) ⋏ (C ≐ ap2 (sumF (sg Q)) D z) ⋏
    mapsAll F P Q B D z ⋏ mapsAll G Q P D B z ⋏ retAll' F G P B z ⋏ retAll' G F Q D z

ipra_subst arrowMatch [subst_ap2,subst_mapsAll,subst_retAll']

theorem arrowMatch.count (h : Γ ⊢[PRAAx] arrowMatch P Q F G A C B D z) :
    Γ ⊢[PRAAx] A ≐ C := by
  ipra_obtain ⟨left,right,forward,backward,retF,retG⟩ := h
  exact left.eqTrans ((finite_bijection F G P Q forward backward retF retG).eqTrans right.eqSymm)

/-- For each source l, both predicates and the two maps use the same parameter ⟨l,z⟩. -/
def arrowComparison (f b P Q F G : PTm 2) (r u v z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    let i := var 0
    let x := Syn.shift u
    let y := Syn.shift v
    arrowMatch P Q F G (inst2 f i x) (inst2 f i y)
      (inst2 b i x) (inst2 b i y) (pairT i (Syn.shift z)))

ipra_subst arrowComparison [Syn.shift_subst,Syn.subst_shift,subst_arrowMatch,subst_inst2,subst_pairT]

theorem arrowComparison.entry (h : Γ ⊢[PRAAx] arrowComparison f b P Q F G r u v z)
    (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] inst2 f l u ≐ inst2 f l v := by
  have m : Γ ⊢[PRAAx] arrowMatch P Q F G (inst2 f l u) (inst2 f l v)
      (inst2 b l u) (inst2 b l v) (pairT l z) := by
    ipra_elim h at l with [hl] using [arrowComparison,subst_arrowMatch,subst_inst2,subst_pairT]
  exact arrowMatch.count m

theorem arrowComparison.mass (h : Γ ⊢[PRAAx] arrowComparison f b P Q F G r u v z) :
    Γ ⊢[PRAAx] ap2 (sumF f) r u ≐ ap2 (sumF f) r v := by
  apply sum_congr_bounded
  ipra_enter [hl]
  exact arrowMatch.count (h.allOpen.wk.impE hl)

theorem countMass_positive (hj : Γ ⊢[PRAAx] lt j r)
    (nz : Γ ⊢[PRAAx] neg (inst2 f j u ≐ zero)) :
    Γ ⊢[PRAAx] le one (ap2 (sumF f) r u) :=
  le_trans (OrderTactics.one_le_of_ne_zero nz) (term_le_sum f hj)

theorem arrowComparison.positive (h : Γ ⊢[PRAAx] arrowComparison f b P Q F G r u v z)
    (hj : Γ ⊢[PRAAx] lt j r) (nz : Γ ⊢[PRAAx] neg (inst2 f j u ≐ zero)) :
    Γ ⊢[PRAAx] le one (ap2 (sumF f) r v) :=
  le_congr (.eqRefl one) (arrowComparison.mass h) (countMass_positive hj nz)

theorem arrowComparison.divide_supported (h : Γ ⊢[PRAAx] arrowComparison f b P Q F G r u v z)
    (hj : Γ ⊢[PRAAx] lt j r) (nz : Γ ⊢[PRAAx] neg (inst2 f j u ≐ zero))
    (value : Γ ⊢[PRAAx] rationalEq A C) :
    Γ ⊢[PRAAx] divide A (natCode (ap2 (sumF f) r v)) ≐ divide C (natCode (ap2 (sumF f) r u)) :=
  divide_rationalEq_congr (nat_nonzero _ (arrowComparison.positive h hj nz)) value
    (rationalEq_of_eq (natCode_congr (arrowComparison.mass h).eqSymm))

#print axioms arrowMatch.count
#print axioms arrowComparison.entry
#print axioms arrowComparison.mass
#print axioms countMass_positive
#print axioms arrowComparison.positive
#print axioms arrowComparison.divide_supported

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
