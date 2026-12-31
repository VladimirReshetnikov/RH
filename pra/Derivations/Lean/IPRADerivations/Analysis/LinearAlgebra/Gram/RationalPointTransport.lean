import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassLookup

/-! # Recovering a rational transport from a class lookup

A successful comparison already found a matrix. Use that same matrix
at every prime, undoing the padding separately at the two ends. Neither
a trace bound nor an existential witness principle is needed to read it. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches Labels Stable code)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalMatrixAlgebra (integralRect subst_integralRect identityMat matEq matMul_congr_left
  matMul_congr_right)
open RationalMatrixValuation (modAt subst_modAt fixesRows subst_fixesRows)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : TransportLevel} {L V : PTm 2}

def pairWitness (F : TransportLevel) (L V : PTm 2) (E a C U h K c w i j z : PTm n) :=
  let D := pairCutoff V i j z
  let t := paddedArg E C U h K z D
  witness F (paddedRows L V) E a (basisTraceGram E C h) U h D c w (t i) (t j)

def pairAccepts (F : TransportLevel) (L V : PTm 2) (E a C U h K c γ i j z : PTm n) :=
  let D := pairCutoff V i j z
  let t := paddedArg E C U h K z D
  accepts F (paddedRows L V) E a (basisTraceGram E C h) U h D c γ (t i) (t j)

ipra_subst pairWitness [subst_witness,subst_basisTraceGram,subst_pairCutoff,subst_paddedArg]
ipra_subst pairAccepts [subst_accepts,subst_basisTraceGram,subst_pairCutoff,subst_paddedArg]

/-- Use each original support separately. -/
def pairChange (L V : PTm 2) (p m γ i j z : PTm n) :=
  let g := fun r => point L p (fstT (inst2 V r z)) m (sndT (inst2 V r z))
  transport (g i) (g j) γ m

ipra_subst pairChange [subst_transport,subst_point,subst_inst2,subst_fstT,subst_sndT]

theorem pair_change_congr {m δ γ : PTm n} (L V : PTm 2) (l i j z : PTm n)
    (eq : Γ ⊢[PRAAx] matEq δ γ m m) :
    Γ ⊢[PRAAx] matEq (pairChange L V l m δ i j z) (pairChange L V l m γ i j z) m m :=
  matMul_congr_left _ m m m (matMul_congr_right _ m m m eq)

theorem pair_change (L V : PTm 2) (p E C U h K γ i j z : PTm n) :
    let D := pairCutoff V i j z
    let t := paddedArg E C U h K z D
    Γ ⊢[PRAAx] changeAt (paddedRows L V) p (U*h) D γ (t i) (t j) ≐ pairChange L V p (U*h) γ i j z := by
  dsimp only [changeAt,paddedArg,pairChange]
  let D := pairCutoff V i j z
  ipra_rw [padded_point L V p E C U h K z D i (le_add_right _ _),
    padded_point L V p E C U h K z D j (le_add_left _ _)] using [subst_transport]

/-- The two input programs and the original support cutoffs may differ. -/
theorem coded_change (L R : PTm 2) (p m γ D B t u z : PTm n) :
    Γ ⊢[PRAAx] pairChange codeRows codeIndex p m γ (pointCode L D t) (pointCode R B u) z ≐
      transport (point L p D m t) (point R p B m u) γ m := by
  dsimp only [pairChange]
  rw [codeIndex_at,codeIndex_at]
  ipra_rw [pointCode_point L p m D t,pointCode_point R p m B u] using [subst_transport]

section Rows

variable {E a C U h K c w γ i j z p D t u : PTm n}

theorem pairTest_accepts (hit : Γ ⊢[PRAAx] pairTest F L V E a C U h K c w i j z ≐ zero) :
    Γ ⊢[PRAAx] pairAccepts F L V E a C U h K c (pairWitness F L V E a C U h K c w i j z) i j z := by
  dsimp only [pairTest] at hit
  exact witness_spec (add_eq_zero_right hit)

theorem pair_integral (f : Γ ⊢[PRAAx] pairAccepts F L V E a C U h K c γ i j z)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (pairChange L V p (U*h) γ i j z) (U*h) (U*h) := by
  dsimp only [pairAccepts] at f
  have g := change_integral (accepts_maximal f).andE₂.andE₁ hp
  ipra_rw [pair_change] at g using [subst_integralRect]
  exact g

theorem pair_principal (f : Γ ⊢[PRAAx] pairAccepts .principal L V E a C U h K c γ i j z)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le p c) :
    Γ ⊢[PRAAx] modAt p (val p c) (pairChange L V p (U*h) γ i j z) (identityMat (U*h)) (U*h) (U*h) := by
  dsimp only [pairAccepts,accepts] at f
  have g := principal_change_at f.andE₂.andE₂ hp hc
  ipra_rw [pair_change] at g using [subst_modAt]
  exact g

theorem pair_mark {W : PTm 2} {k : PTm n}
    (f : Γ ⊢[PRAAx] pairAccepts (.rows W) L V E a C U h K c γ i j z)
    (hk : Γ ⊢[PRAAx] lt k (fstT c)) (hp : Γ ⊢[PRAAx] prime (fstT (inst2 W k (sndT c)))) :
    let r := inst2 W k (sndT c)
    Γ ⊢[PRAAx] fixesRows (fstT r) one (sndT (sndT r)) (fstT (sndT r))
      (pairChange L V (fstT r) (U*h) γ i j z) (U*h) := by
  dsimp only [pairAccepts,accepts] at f
  have g := row_mark_at f.andE₂ hk hp
  dsimp only at g
  ipra_rw [pair_change] at g using [subst_fixesRows]
  exact g

theorem coded_accepts
    (f : Γ ⊢[PRAAx] pairAccepts F codeRows codeIndex E a C U h K c γ
      (pointCode L D t) (pointCode L D u) z) :
    Γ ⊢[PRAAx] accepts F L E a (basisTraceGram E C h) U h D c γ t u := by
  have e := pair_same (Γ := Γ) codeRows codeIndex E C U h K (pointCode L D t) (pointCode L D u) z
  rw [codeIndex_at,codeIndex_at] at e
  exact same_point_accepts
    (same_point_trans e.andE₁ (same_point_symm (pointCode_same L (U*h) D t)))
    (same_point_trans e.andE₂ (same_point_symm (pointCode_same L (U*h) D u))) f

end Rows

variable {E a C U h K c w : PTm 1}

theorem pointRelation_accepts {i j y : PTm n}
    (hit : Γ ⊢[PRAAx] inst3 (pointRelation F L V E a C U h K c w) i j y ≐ zero) :
    let γ := pairWitness F L V (inst1 E y) (inst1 a y) (inst1 C y) (inst1 U y) (inst1 h y)
      (inst1 K y) (inst1 c y) (inst1 w y) i j y
    Γ ⊢[PRAAx] pairAccepts F L V (inst1 E y) (inst1 a y) (inst1 C y) (inst1 U y) (inst1 h y)
      (inst1 K y) (inst1 c y) γ i j y := by
  rw [pointRelation_at] at hit
  exact pairTest_accepts hit

variable {M : PRAModel} {x : M.V} {B b y i j D t u : PTm 1}

theorem indexed_transport {active : PTm 1 → Prop}
    (s : Stable M x (pointRelation F L V E a C U h K c w) b y)
    (labels : ∀ N, Labels M x (pointRelation F L V E a C U h K c w) N y B active)
    (ai : active i) (aj : active j)
    (eq : let R := pointRelation F L V E a C U h K c w
      (code R b y i ≐ code R b y j) ∈ theory M x) :
    let γ := pairWitness F L V (inst1 E y) (inst1 a y) (inst1 C y) (inst1 U y) (inst1 h y)
      (inst1 K y) (inst1 c y) (inst1 w y) i j y
    pairAccepts F L V (inst1 E y) (inst1 a y) (inst1 C y) (inst1 U y) (inst1 h y)
      (inst1 K y) (inst1 c y) γ i j y ∈ theory M x := by
  have self : ∀ k, active k → Matches M x (pointRelation F L V E a C U h K c w) y k k := by
    intro k ok
    refine ((labels (succ k)).self_iff ?_).mpr ok
    ipra_derive []
    exact Order.lt_succ_of_le (le_refl _)
  have hit := (s.code_iff (Labels.symmetricOnSelf labels) (self i ai) (self j aj)).mpr eq
  unfold Matches at hit
  dsimp only
  ipra_derive [hit]
  exact pointRelation_accepts hit

theorem lookup_transport
    (s : Stable M x (pointRelation F codeRows codeIndex E a C U h K c w) b y)
    (labels : ∀ N, Labels M x (pointRelation F codeRows codeIndex E a C U h K c w) N y B
      (activeRow M x (isometricMask codeRows codeIndex E a C U h) y))
    (f : pointAt L E a C U h y D t ∈ theory M x)
    (g : pointAt L E a C U h y D u ∈ theory M x)
    (eq : let R := pointRelation F codeRows codeIndex E a C U h K c w
      (code R b y (pointCode L D t) ≐ code R b y (pointCode L D u)) ∈ theory M x) :
    let γ := pairWitness F codeRows codeIndex (inst1 E y) (inst1 a y) (inst1 C y) (inst1 U y) (inst1 h y)
      (inst1 K y) (inst1 c y) (inst1 w y) (pointCode L D t) (pointCode L D u) y
    accepts F L (inst1 E y) (inst1 a y) (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y))
      (inst1 U y) (inst1 h y) D (inst1 c y) γ t u ∈ theory M x := by
  have found := indexed_transport s labels (point_active f) (point_active g) eq
  dsimp only at found ⊢
  ipra_derive [found]
  exact coded_accepts found

#print axioms subst_pairWitness
#print axioms subst_pairAccepts
#print axioms subst_pairChange
#print axioms pair_change_congr
#print axioms pair_change
#print axioms coded_change
#print axioms pairTest_accepts
#print axioms pair_integral
#print axioms pair_principal
#print axioms pair_mark
#print axioms coded_accepts
#print axioms pointRelation_accepts
#print axioms indexed_transport
#print axioms lookup_transport

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
