/*
 * To change this template, choose Tools | Templates
 * and open the template in the editor.
 */
package org.calclogic.kernel.lambdacalculo;

import java.io.Serializable;

/**
 *
 * @author federico
 */
public abstract class Indice implements Cloneable, Serializable{
     
    public int orden;
    public int maxNesting;
    
    public abstract String toString();
    
    @Override
    protected abstract Object clone() throws CloneNotSupportedException;
    
}
