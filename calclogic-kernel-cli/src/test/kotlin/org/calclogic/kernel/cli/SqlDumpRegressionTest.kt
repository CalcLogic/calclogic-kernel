package org.calclogic.kernel.cli

import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Assumptions.assumeTrue
import org.junit.jupiter.api.Test
import java.io.File

class SqlDumpRegressionTest {

    @Test
    fun verifyStandaloneCoreProofTerm() {
        val proven = CalcLogicVerifierCli.verifyTerm("A^{= \\Phi_{} (\\Phi_{bb} c_{7} c_{7})}")
        assertNotNull(proven)
    }

    @Test
    fun verifyAllSolvedProofsInSetTheoryArithmeticDump() {
        val candidates = listOf(
            File("../miniproyectoSepDic2017/dbSetTheoryArithmetic.sql"),
            File("../../miniproyectoSepDic2017/dbSetTheoryArithmetic.sql"),
            File("c:/Users/Asus/Desktop/maestria/tesis/miniproyectoSepDic2017/dbSetTheoryArithmetic.sql")
        )
        val dumpFile = candidates.firstOrNull { it.exists() && it.isFile }
        assumeTrue(dumpFile != null, "Skipping full dump regression: dbSetTheoryArithmetic.sql not present")

        val report = CalcLogicVerifierCli.verifyDump(dumpFile!!)
        println("Full DB regression: ${report.verifiedCount}/${report.totalProofs} proofs verified in ${report.elapsedMs} ms")
        if (!report.allPassed) {
            report.failures.take(15).forEach { f ->
                println("  FAIL [sol=${f.solution.solutionId}, theo=${f.solution.theoremNumber}, user=${f.solution.userLogin}]: ${f.reason}")
            }
        }
        assertTrue(report.totalProofs > 100, "Expected >100 solved proofs in dbSetTheoryArithmetic.sql, found ${report.totalProofs}")
        assertEquals(report.totalProofs, report.verifiedCount, "Some proofs failed kernel verification (${report.failures.size} failures)")
    }
}
