import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiPotential

/-! # Bounding a Jacobi potential by the squared total energy -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianMatrixEnergy (column total column_at subst_column subst_total)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (qnormSq)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGaussianRealPart (rational_sum_zero)
open RationalJacobi (subst_sq)
open RationalOrderLaws (sq_nonneg)
open GaussianRationalMetric (squaredTolerance subst_squaredTolerance squared_tolerance_represents
  comparison_to_cleared)
open RationalArithmetic (multiply represents)
open RationalDivision (subtract)
open RationalRepresentationOrder (nonneg_part_represents)
open RationalRepresentations (represents_multiply scalar_congr)
open RationalSignedInteger (natCode natCode_represents subst_natCode)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k i : PTm n}

theorem column_nonneg (T m i : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (column T m i) := by
  ipra_induct m using [subst_rationalLE,subst_scalarZero,subst_column]
  · exact rationalLE_congr (.eqRefl _) (column_zero _ _).eqSymm (reflexive _)
  · ipra_step [ih] using [subst_rationalLE,subst_scalarZero,subst_column]
    ipra_scope r sh Δ shifting [T,i]
    let u := cell T' r i'
    have h := (nonneg (sq_nonneg (Γ := Δ) (fstT u))).add (nonneg (sq_nonneg (sndT u)))
    apply deriveNN
    rw [exactEq (column_succ _ _ _),value_add]
    exact (nonneg ih).add h

theorem total_succ (T m k : PTm n) :
    Γ ⊢[PRAAx] total T m (succ k) ≐ add (total T m k) (column T m k) :=
  (RationalFiniteSum.sum_succ _ _ _).eqTrans (add_congr (.eqRefl _) (column_at _ _ _))

theorem potential_succ (T m k : PTm n) :
    Γ ⊢[PRAAx] potential T m (succ k) ≐ add (potential T m k) (RationalJacobi.sq (column T m k)) :=
  (RationalFiniteSum.sum_succ _ _ _).eqTrans (add_congr (.eqRefl _) (moment_at true _ _ _))

def controlled (T m k : PTm n) :=
  rationalLE scalarZero (total T m k) ⋏ rationalLE scalarZero (potential T m k) ⋏
    rationalLE (potential T m k) (RationalJacobi.sq (total T m k))

ipra_subst controlled [subst_rationalLE,subst_total,subst_potential,subst_sq]

theorem controlled_zero (T m : PTm n) : Γ ⊢[PRAAx] controlled T m zero := by
  have t : Γ ⊢[PRAAx] total T m zero ≐ scalarZero := rational_sum_zero _ _
  have p : Γ ⊢[PRAAx] potential T m zero ≐ scalarZero := rational_sum_zero _ _
  exact .andI (rationalLE_congr (.eqRefl _) t.eqSymm (reflexive _)) (.andI
    (rationalLE_congr (.eqRefl _) p.eqSymm (reflexive _))
    (rationalLE_congr p.eqSymm (.eqRefl _) (sq_nonneg _)))

theorem controlled_succ (h : Γ ⊢[PRAAx] controlled T m k) :
    Γ ⊢[PRAAx] controlled T m (succ k) := by
  have t := exactEq (total_succ (Γ := Γ) T m k)
  have p := exactEq (potential_succ (Γ := Γ) T m k)
  have a := nonneg (column_nonneg (Γ := Γ) T m k)
  refine .andI (deriveNN ?_) (.andI (deriveNN ?_) (deriveLE ?_))
  · rw [t,value_add]
    exact (nonneg h.andE₁).add a
  · rw [p,value_add]
    exact (nonneg h.andE₂.andE₁).add (nonneg (sq_nonneg _))
  · have e := nonnegDiff h.andE₂.andE₂
    have c := (nonneg h.andE₁).mul a
    rw [p]
    ipra_scalar_norm [RationalJacobi.sq] at e ⊢
    rw [t,value_add]
    convert e.add (c.add c) using 1
    ring

theorem potential_bound (T m k : PTm n) : Γ ⊢[PRAAx] controlled T m k := by
  ipra_induct k (⟨trivial,trivial,trivial⟩) using [subst_controlled]
  · exact controlled_zero _ _
  · ipra_step [ih] using [subst_controlled]
    exact controlled_succ ih


/-- Unspent potential, bounded above by its initial value after each rotation. -/
def remaining (T m k : PTm n) := subtract (RationalJacobi.sq (total T m k)) (potential T m k)

def spent (j Q : PTm n) := multiply (natCode j) (squaredTolerance one Q)

/-- One more than the integral part of the initial unspent potential times Q². -/
def fuel (T m k Q : PTm n) :=
  let r := remaining T m k
  let a := numeratorOf r
  succ (quo (monus a.pos a.neg * (Q*Q)) (denominatorOf r))

ipra_subst remaining [subst_sq,subst_total,subst_potential]
ipra_subst spent [subst_natCode,subst_squaredTolerance]
ipra_subst fuel [numeratorOf,denominatorOf,subst_remaining]

theorem remaining_nonneg (T m k : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (remaining T m k) :=
  (RationalOrderLaws.rationalLE_iff_zero_le_subtract _ _).iffMp (potential_bound T m k).andE₂.andE₂

theorem spent_represents {Q : PTm n} (j : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] represents (spent j Q) (ZT.ofNat j) (Q*Q) := by
  have h := represents_multiply _ _ _ _ _ _ (natCode_represents j) (squared_tolerance_represents one Q hq)
  refine scalar_congr (.eqRefl _) ?_ (LeanProofs.IPRA.one_mul _) h
  apply ZT.derive
  ipra_simps
  ring

theorem within_fuel {Q j : PTm n} (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] rationalLE (spent j Q) (remaining T m k)) :
    Γ ⊢[PRAAx] lt j (fuel T m k Q) := by
  have e := comparison_to_cleared _ _ _ _ _ _ (spent_represents j hq)
    (nonneg_part_represents (remaining_nonneg T m k)) h
  exact Order.lt_succ_of_le (Division.le_quo_of_mul_le (.eqRefl _) e)

#print axioms subst_controlled
#print axioms subst_remaining
#print axioms subst_spent
#print axioms subst_fuel
#print axioms column_nonneg
#print axioms total_succ
#print axioms potential_succ
#print axioms controlled_zero
#print axioms controlled_succ
#print axioms potential_bound
#print axioms remaining_nonneg
#print axioms spent_represents
#print axioms within_fuel

end LeanProofs.IPRA.Analysis.GaussianJacobi
