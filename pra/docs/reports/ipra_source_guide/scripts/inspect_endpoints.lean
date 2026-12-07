/-! Inspection aid for the guide at commit 98825ce552715e0932f62d0706fec59bab88826f.
This file was not compiled during the review (Lean/Lake unavailable).
Run from the pinned repository with lake env lean /absolute/path/to/this/file. -/

import IPRADerivations.Algebra.CayleyHamiltonGeneral
import IPRADerivations.DiophantineNumberTheory.FourSquares
import IPRADerivations.DiophantineNumberTheory.QuadraticReciprocity
import IPRADerivations.Combinatorics.BellPeriodExists
import IPRADerivations.DiophantineNumberTheory.MinkowskiCertificate
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.FinalPNT
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EulerDomination
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronGRHEndpoint

-- object theorem scheme: Matrix dimension external; coefficient minor ordering uses noncomputable finite list selection.
#check LeanProofs.IPRA.Algebra.CayleyHamiltonGeneral.cayley_hamilton
#print axioms LeanProofs.IPRA.Algebra.CayleyHamiltonGeneral.cayley_hamilton

-- closed object theorem: Witness bounds supplied by witness_le; finite brute-force search does not claim fast bit complexity.
#check LeanProofs.IPRA.DiophantineNumberTheory.FourSquares.lagrange
#print axioms LeanProofs.IPRA.DiophantineNumberTheory.FourSquares.lagrange

-- closed object theorem: Sign bit compiler connected by reflection to modular nonsquareness.
#check LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocity.quadratic_reciprocity
#print axioms LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocity.quadratic_reciprocity

-- closed object theorem: Modulus and sequence index internal.
#check LeanProofs.IPRA.Combinatorics.BellPeriodExists.bell_uniform_period_closed
#print axioms LeanProofs.IPRA.Combinatorics.BellPeriodExists.bell_uniform_period_closed

-- closed object formula scheme: Dimension and numerical data internal; arbitrary fixed membership formula external; Inside/symmetry/midpoint contracts.
#check LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCertificate.certificate_closed
#print axioms LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCertificate.certificate_closed

-- object derivation rule: k and m internal; requires k>=1 and m above an explicit primitive recursive threshold; no analytic PNT premise.
#check LeanProofs.IPRA.AnalyticNumberTheory.FinalPNT.arith_pnt
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.FinalPNT.arith_pnt

-- closed object theorem: k is internally quantified; constructs the explicit numerical cutoff rather than assuming divergent infinite-series semantics.
#check LeanProofs.IPRA.AnalyticNumberTheory.EulerDomination.prime_reciprocal
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.EulerDomination.prime_reciprocal

-- conditional object derivation rule: The report-acceptance premise is not discharged by this theorem; this is a final receiver, not an unconditional GRH proof.
#check LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronGRHEndpoint.grh_of_reports_with_computed_principal
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronGRHEndpoint.grh_of_reports_with_computed_principal

