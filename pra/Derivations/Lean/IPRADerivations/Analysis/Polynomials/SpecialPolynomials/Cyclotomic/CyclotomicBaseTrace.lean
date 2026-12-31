import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitField
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiKrylovReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitTable

/-! # Comparing the power table with a split trace order

A split generator of the right degree at one prime suffices for the
change of basis. Only the transfer of the field law needs a split field.
The generator and starting column can be fixed before choosing the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalKrylovMatrix (krylov subst_krylov)
open RationalMatrixAlgebra (integralRect subst_integralRect matEq subst_matEq matMul subst_matMul)
open RationalMatrixValuation (primitiveRows subst_primitiveRows)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (SplitField SplitGenerator RowGenerator)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalRegularTransport (lastColumn)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (stdCol subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h P : PTm n}
  {A : TraceOrder n} {G : RowGenerator n}

/-- A nonsingular change of basis carrying the computed generator to T. -/
def baseTransport (P T X : PTm n) :=
  let d := phi P
  let J := krylov T X d
  nonzero (determinant J d) ⋏ matEq (matMul T J d d d)
    (matMul J (entry (baseTable P) one) d d d) d d

ipra_subst baseTransport [phi,subst_krylov,subst_nonzero,subst_determinant,subst_matEq,
  subst_matMul,subst_entry,subst_baseTable]

theorem trace_rows_of_generator (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P)
    (degree : Γ ⊢[PRAAx] A.dim ≐ phi P) (g : SplitGenerator Γ q P A G) :
    let m := phi P
    let H := splitTable G.F q h P m G.z
    Γ ⊢[PRAAx] integerRect G.T m m ⋏ integralRect q G.X m one ⋏
      splitRows q h P G.T m H ⋏ normalized q P H G.X m := by
  have rows : Γ ⊢[PRAAx] primitiveRows G.F q P G.T G.X (phi P) G.z := by
    ipra_rw [← degree] using [subst_primitiveRows]
    exact g.rows
  have it : Γ ⊢[PRAAx] integerRect G.T (phi P) (phi P) := by
    ipra_rw [← degree] using [subst_integerRect]
    exact g.integer
  have ix : Γ ⊢[PRAAx] integralRect q G.X (phi P) one := by
    ipra_rw [← degree] using [subst_integralRect]
    exact g.column
  exact .andI it (.andI ix (splitTable_spec hq hh level rows))

theorem trace_rows (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (f : SplitField Γ q P A G) :
    let m := phi P
    let H := splitTable G.F q h P m G.z
    Γ ⊢[PRAAx] integerRect G.T m m ⋏ integralRect q G.X m one ⋏
      splitRows q h P G.T m H ⋏ normalized q P H G.X m :=
  trace_rows_of_generator hq hh level f.degree f.generator

private theorem trace_test (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (degree : Γ ⊢[PRAAx] A.dim ≐ phi P) (g : SplitGenerator Γ q P A G)
    (readings : Γ ⊢[PRAAx] wrapReadings q h P (lastPower P) (phi P)) :
    let m := phi P
    let H := splitTable G.F q h P m G.z
    Γ ⊢[PRAAx] integerRect G.T m m ⋏ integralRect q G.X m one ⋏
      splitRows q h P G.T m H ⋏ normalized q P H G.X m ⋏
      relationRows q P H G.T G.X (lastPower P) m := by
  ipra_rcases trace_rows_of_generator hq hh level degree g as ⟨it,ix,rows,norm⟩
  have iw := integral_of_integer hq (lastPower_integer hP hd)
  have agree := wrap_agreement hq (integral_of_integer hq it) ix rows norm iw readings
  exact .andI it (.andI ix (.andI rows (.andI norm agree)))

theorem base_transport_of_generator (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (degree : Γ ⊢[PRAAx] A.dim ≐ phi P) (g : SplitGenerator Γ q P A G)
    (large : Γ ⊢[PRAAx] lt (relationHeight G.T G.X (lastPower P) (phi P)) q)
    (readings : Γ ⊢[PRAAx] wrapReadings q h P (lastPower P) (phi P)) :
    Γ ⊢[PRAAx] baseTransport P G.T G.X := by
  ipra_rcases trace_test hq hh level hP hd degree g readings as ⟨it,ix,rows,norm,agree⟩
  have iw := integral_of_integer hq (lastPower_integer hP hd)
  have last : Γ ⊢[PRAAx] lastColumn (baseTable P) G.T G.X (phi P) :=
    exact_relation hq hh level (le_refl _) it ix iw rows norm large agree
  exact krylov_of_split_rows hq hh level (le_refl _) hd (base_power hP)
    (base_generator_integer hP hd) (integral_of_integer hq it) ix rows norm last

theorem base_transport_of_trace (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (f : SplitField Γ q P A G)
    (large : Γ ⊢[PRAAx] lt (relationHeight G.T G.X (lastPower P) (phi P)) q)
    (readings : Γ ⊢[PRAAx] wrapReadings q h P (lastPower P) (phi P)) :
    Γ ⊢[PRAAx] baseTransport P G.T G.X :=
  base_transport_of_generator hq hh level f.positive hd f.degree f.generator large readings

theorem base_field_of_trace (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (f : SplitField Γ q P A G)
    (large : Γ ⊢[PRAAx] lt (relationHeight G.T G.X (lastPower P) (phi P)) q)
    (readings : Γ ⊢[PRAAx] wrapReadings q h P (lastPower P) (phi P)) :
    Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P) := by
  ipra_rcases trace_test hq hh level f.positive hd f.degree f.generator readings as
    ⟨it,ix,rows,norm,agree⟩
  refine base_field_of_split (F := A.E) (a := A.a) f.positive hd hq hh level ?_ ?_
    it ix rows norm large agree
  · ipra_rw [← f.degree] using [subst_isRatField]
    exact f.field
  · ipra_rw [← f.degree] using [subst_inRegAlg]
    exact f.generator.regular

#print axioms subst_baseTransport
#print axioms trace_rows_of_generator
#print axioms trace_rows
#print axioms base_transport_of_generator
#print axioms base_transport_of_trace
#print axioms base_field_of_trace

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
