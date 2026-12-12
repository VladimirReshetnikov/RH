import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedEvaluator

/-! The actual selected column has the energy of the filled group
projection. Apply the finite class estimate before summing classes,
so no dimension factor is paid for the Weyl filling. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedMetric

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table_lookup)
open GaussianRationalMetric (bounded)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr rationalEq_congr)
open RationalConvexSecants (scale)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalFillingValueRows (valueRows)
open TerminalGeneratorProjection (target)
open TerminalGeneratorReference (referenceClasses)
open TerminalGeneratorSide (reference)
open TerminalGoodProjectionNorm (good_projection_filling_norm_bound)
open TerminalRestrictedEvaluator (coeff coeffBody chains column filled_at)
open TerminalRowGramDiagonal (diagonalValue norm_body_at)
open TerminalRowGramHadamardSchedule (columnCaps)
open TerminalRowGramVariation (entriesBounded rowBound)
open TerminalSourceProjectedCoordinates (projectionFactor)
open TerminalSourceShortNorm (classRows sourceClassNormCaps source_short_norm_at
  source_short_norm_le_class_count class_count_scale)
open TerminalThetaPolynomial (group)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def coefficients (U m i G : PTm n) := Fm.all (lt (var 0) (Syn.shift G) ⟶
  bounded (target (cell (group (Syn.shift U)) (var 0) zero) (Syn.shift m) (Syn.shift i))
    (Syn.shift G) one)

def energy (F U m i b N G X L : PTm n) :=
  columnCaps w (valueRows (matrix F b N) (chains U m i N G X) b N G) b G zero L

def classes (F P m i c b N G X j L : PTm n) := Fm.all (lt (var 0) (Syn.shift c) ⟶
  coefficients (cell (Syn.shift P) (var 0) (Syn.shift j)) (Syn.shift m) (Syn.shift i) (Syn.shift G) ⋏
  energy (Syn.shift F) (cell (Syn.shift P) (var 0) (Syn.shift j)) (Syn.shift m) (Syn.shift i)
    (Syn.shift b) (Syn.shift N) (Syn.shift G) (Syn.shift X) (Syn.shift L))

ipra_subst coefficients [Syn.subst_shift,Syn.shift_subst]
ipra_subst energy
ipra_subst classes [Syn.subst_shift,Syn.shift_subst]

theorem coeff_bound (U m i G : PTm n) (h : Γ ⊢[PRAAx] coefficients U m i G) :
    Γ ⊢[PRAAx] entriesBounded (coeff U m i G) G one G := by
  unfold entriesBounded rowBound
  ipra_enter [ht] with [h]
  ipra_scope t sh Δ shifting [U,m,i,G]
  ipra_specialize h at t as cost with [ht] using [coefficients]
  ipra_enter [hz] with [ht,cost]
  ipra_scope z sh₂ Ω shifting [U',m',i',G',t]
  have read : Ω ⊢[PRAAx] cell (coeff U'' m'' i'' G'') t' z ≐ target (cell (group U'') t' zero) m'' i'' := by
    refine (table_lookup coeffBody G'' one (pairT U'' (pairT m'' i'')) t' z ht hz).eqTrans ?_
    ipra_eval [coeffBody]
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) cost

theorem filled_energy (A P m i c b N k G X r p j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] diagonalValue w (classRows A (referenceClasses P m i c N k G X r) b N k p) b zero j ≐
      diagonalValue w (valueRows A (column (cell P p j) m i N G X) b N one) b zero zero := by
  apply RationalFiniteSum.sum_ext
  ipra_enter [hu] with [hp,hr,hj]
  ipra_scope u sh Δ shifting [A,P,m,i,c,b,N,k,G,X,r,p,j]
  let S := classRows A' (referenceClasses P' m' i' c' N' k' G' X' r') b' N' k' p'
  let T := valueRows A' (column (cell P' p' j') m' i' N' G' X') b' N' one
  have a := filled_at A' P' m' i' c' b' N' k' G' X' r' p' u j' hp hu hr hj
  have e := (norm_body_at w S zero j' u).eqTrans
    ((multiply_congr (.eqRefl _) (qnormSq_congr a)).eqTrans (norm_body_at w T zero zero u).eqSymm)
  exact rationalEq_congr e.eqSymm (.eqRefl _) (.eqRefl _)

theorem selected (F P m i c b N k G X r j L : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r)
    (h : Γ ⊢[PRAAx] classes F P m i c b N G X j L) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w (reference F P m i c b N k G X r) (b*c) zero j)
      (scale (projectionFactor c G) L) := by
  let A := matrix F b N
  let S := referenceClasses P m i c N k G X r
  let v := (G*G)*(G*G)
  have cap : Γ ⊢[PRAAx] sourceClassNormCaps A S c b N k j (scale v L) := by
    dsimp only [A,S,v,sourceClassNormCaps]
    ipra_enter [hp] with [hr,hj,h] using [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]
    ipra_scope p sh Δ shifting [F,P,m,i,c,b,N,k,G,X,r,j,L]
    ipra_specialize h at p as row with [hp] using [classes]
    let Z := matrix F' b' N'
    let U := cell P' p j'
    have read := filled_energy Z P' m' i' c' b' N' k' G' X' r' p j' hp hr hj
    exact rationalLE_congr read.eqSymm (.eqRefl _) (good_projection_filling_norm_bound Z
      (chains U m' i' N' G' X') (coeff U m' i' G') b' N' G' L'
      (coeff_bound U m' i' G' row.andE₁) row.andE₂)
  have live := le_trans hj hr
  exact rationalLE_congr (source_short_norm_at A S c b N k j hb live) (class_count_scale c v L)
    (source_short_norm_le_class_count A S c b N k j (scale v L) live (RationalArithmetic.multiply_guard _ _) cap)

#print axioms coeff_bound
#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedMetric
