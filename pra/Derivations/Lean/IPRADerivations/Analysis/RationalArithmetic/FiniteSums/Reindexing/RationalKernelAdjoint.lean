import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! A finite adjoint formula. The pullback and pushforward are coded
rational matrix actions, with the same kernel in opposite orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalKernel

open_ipra
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (L R : PTm 2) (K : PTm 3)

def pairing (N y : PTm n) := sum (multiply L R) N y
ipra_subst pairing

def pulls (P : PTm 2) (N M y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 P (var 0) (Syn.shift y) ≐
    row (second R K) (var 0) (Syn.shift M) (Syn.shift y))

def pushes (Q : PTm 2) (N M y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ inst2 Q (var 0) (Syn.shift y) ≐
    column (first L K) (var 0) (Syn.shift N) (Syn.shift y))

theorem multiply_at (i y : PTm n) :
    inst2 (multiply L R) i y = multiply (inst2 L i y) (inst2 R i y) := by
  unfold inst2
  rw [subst_multiply]

theorem row_pair (P : PTm 2) (N M y : PTm n)
    (h : Γ ⊢[PRAAx] pulls R K P N M y) :
    Γ ⊢[PRAAx] pairing L P N y ≐ rowFirst (tensor L R K) N M y := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  rw [multiply_at]
  exact (multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi)).eqTrans
    ((row_value L R K _ _ _).eqSymm.eqTrans (row_sum_at _ _ _ _).eqSymm)

theorem column_pair (Q : PTm 2) (N M y : PTm n)
    (h : Γ ⊢[PRAAx] pushes L K Q N M y) :
    Γ ⊢[PRAAx] pairing Q R M y ≐ columnFirst (tensor L R K) N M y := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  rw [multiply_at]
  refine (multiply_commutative _ _).eqTrans ?_
  exact (multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi)).eqTrans
    ((column_value L R K _ _ _).eqSymm.eqTrans (column_sum_at _ _ _ _).eqSymm)

theorem adjoint (P Q : PTm 2) (N M y : PTm n)
    (a : Γ ⊢[PRAAx] pulls R K P N M y) (b : Γ ⊢[PRAAx] pushes L K Q N M y) :
    Γ ⊢[PRAAx] pairing L P N y ≐ pairing Q R M y :=
  (row_pair L R K P N M y a).eqTrans
    ((RationalFiniteFubini.fubini _ _ _ _).eqTrans (column_pair L R K Q N M y b).eqSymm)

def covariant (Q : PTm 2) (N M y c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    column (first L K) (var 0) (Syn.shift N) (Syn.shift y) ≐
      multiply (Syn.shift c) (inst2 Q (var 0) (Syn.shift y)))

theorem covariant_column (Q : PTm 2) (N M y c : PTm n)
    (h : Γ ⊢[PRAAx] covariant L K Q N M y c) :
    Γ ⊢[PRAAx] columnFirst (tensor L R K) N M y ≐ multiply c (pairing Q R M y) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  refine (column_sum_at _ _ _ _).eqTrans ((column_value _ _ _ _ _ _).eqTrans ?_)
  refine (multiply_commutative _ _).eqTrans ?_
  refine (multiply_congr (h.allOpen.wk.impE hi) (.eqRefl _)).eqTrans ?_
  refine (multiply_associative _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
  unfold RationalFiniteSum.term
  rw [multiply_at]
  exact .eqRefl _

theorem adjoint_scale (P Q : PTm 2) (N M y c : PTm n)
    (a : Γ ⊢[PRAAx] pulls R K P N M y)
    (b : Γ ⊢[PRAAx] covariant L K Q N M y c) :
    Γ ⊢[PRAAx] pairing L P N y ≐ multiply c (pairing Q R M y) :=
  (row_pair L R K P N M y a).eqTrans
    ((RationalFiniteFubini.fubini _ _ _ _).eqTrans (covariant_column L R K Q N M y c b))

#print axioms covariant_column
#print axioms adjoint_scale
#print axioms row_pair
#print axioms column_pair
#print axioms adjoint

end LeanProofs.IPRA.Analysis.RationalKernel
