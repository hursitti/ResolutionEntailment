
class DisjunctClause:

    symbolRep = {'A': 1, 'B': 2, 'C': 4}
    nextBit = 8

    #list of symbols
    def addSymbolUniversal(addedSymbols):
        for symbol in addedSymbols:
            DisjunctClause.symbolRep[symbol] = DisjunctClause.nextBit
            DisjunctClause.nextBit = DisjunctClause.nextBit * 2

    # each symbol paired a negation boolean, and a selfCompliment (negation and non-negation) boolean. negations ^ selfCompliments should be 0
    def __init__(self, symbols, negations, selfCompliments):
        self.symbols = symbols
        self.negations = negations
        self.selfCompliments = selfCompliments

    def buildFromLists(symbols, negations, selfCompliments):
        _symbols = 0
        _negations = 0
        _selfCompliments = 0
        for i in range(0, len(symbols)):
            rep = DisjunctClause.symbolRep[symbols[i]]
            _symbols = _symbols | rep
            if (negations[i]):
                _negations = _negations | rep
            if (selfCompliments[i]):
                _selfCompliments = _selfCompliments | rep
        return DisjunctClause(_symbols, _negations, _selfCompliments)

    def resolvables(self, other):
        # each symbol has to be in both clauses, and it has to appear with its compliment in one clause or accross the two clauses
        return self.symbols & other.symbols & (self.selfCompliments | other.selfCompliments | (self.negations ^ other.negations))


    def newClauses(self, other):
        # chooses rightmost bit as the resolvable variable
        resolvables = self.resolvables(other)
        ret = []
        while resolvables != 0:
            noRightMost = (resolvables & (resolvables - 1))
            chosenResolvable = resolvables - noRightMost
            temp = self.newClause(other, chosenResolvable)
            ret.append(temp)
            resolvables = noRightMost
        return ret


    # pretty sure this works, could stand to test it out more. definitely could have its operations simplified
    def newClause(self, other, chosenResolvable):
        #print(bin(chosenResolvable))

        # common
        symbolIntersect = self.symbols & other.symbols
        addedSelfCompliments = symbolIntersect & (self.negations ^ other.negations)

        # before removing the resolved symbol
        newSymbols = self.symbols | other.symbols
        newNegations = (self.negations | other.negations) - addedSelfCompliments
        newSelfCompliments = self.selfCompliments | other.selfCompliments | addedSelfCompliments

        # removing the resolved symbol
        newSymbols = newSymbols - (chosenResolvable - (chosenResolvable & (self.selfCompliments | other.selfCompliments)))
        newNegations = newNegations + (chosenResolvable & addedSelfCompliments & ((self.selfCompliments & other.negations) | (other.selfCompliments & self.negations)))
        newSelfCompliments = newSelfCompliments - (chosenResolvable - (chosenResolvable & self.selfCompliments & other.selfCompliments))

        #if ((newNegations & newSelfCompliments) != 0 or (newSymbols ^ newNegations) != (newSymbols - newNegations) or (newSymbols ^ newSelfCompliments) != (newSymbols - newSelfCompliments)):
        #    print("WARNING, something has gone wrong")

        return DisjunctClause(newSymbols, newNegations, newSelfCompliments)

    def nullClause(self):
        return self.symbols == 0

    def __eq__(self, other):
        return self.symbols == other.symbols and self.negations == other.negations and self.selfCompliments == self.selfCompliments

    def __hash__(self):
        return hash((self.symbols, self.negations, self.selfCompliments))

    def __repr__(self):
        return "(" + bin(self.symbols) + ", " + bin(self.negations) + ", " + bin(self.selfCompliments) + ")"

# kb is a set of DisjunctClauses, prop is a Disjoint Clause
# returns false if the proposition is not valid with the knowledge base, true otherwise
def resolveKBWithProposiiton (kb, prop):
    kbSet = kb.copy()
    kbSet.add(prop)
    #print(kbSet)
    kbList = list(kbSet)
    noNewClauses = False
    while (not noNewClauses):
        noNewClauses = True
        kbNew = []
        for i1 in range(0, len(kbList)):
            for i2 in range(i1 + 1, len(kbList)):
                newClauses = kbList[i1].newClauses(kbList[i2])
                #print(str(i1) + " " + str(i2) + " " + repr(newClauses))
                if (len(newClauses) == 1 and newClauses[0].nullClause()):
                    return False
                for clause in newClauses:
                    if clause not in kbSet:
                        noNewClauses = False
                        kbNew.append(clause)
        kbSet.update(kbNew)
        kbList = kbList + kbNew
    return True

def test1():
    t1 = DisjunctClause.buildFromLists(['A', 'B'], [False, False], [False, False]) # AvB
    t2 = DisjunctClause.buildFromLists(['A', 'B'], [False, True], [False, False]) # Av~B
    t3 = DisjunctClause.buildFromLists(['A', 'B'], [True, False], [False, False]) # ~AvB
    t4 = DisjunctClause.buildFromLists(['A', 'B'], [True, True], [False, False]) # ~Av~B

    t5 = DisjunctClause.buildFromLists(['A', 'B'], [False, False], [True, False]) # Av~AvB
    t6 = DisjunctClause.buildFromLists(['A', 'B'], [False, False], [False, True]) # AvBv~B
    t7 = DisjunctClause.buildFromLists(['A', 'B'], [False, False], [True, True]) # Av~AvBv~B

    print("t1, t2 " + repr(t1.newClauses(t2)))
    print("t1, t3 " + repr(t1.newClauses(t3)))
    print("t1, t4 " + repr(t1.newClauses(t4)))
    print("t1, t5 " + repr(t1.newClauses(t5)))
    print("t1, t6 " + repr(t1.newClauses(t6)))
    print("t1, t7 " + repr(t1.newClauses(t7)) + "\n")

    print("t2, t3 " + repr(t2.newClauses(t3)))
    print("t2, t4 " + repr(t2.newClauses(t4)))
    print("t2, t5 " + repr(t2.newClauses(t5)))
    print("t2, t6 " + repr(t2.newClauses(t6)))
    print("t2, t7 " + repr(t2.newClauses(t7)) + "\n")

    print("t4, t5 " + repr(t4.newClauses(t5)))
    print("t4, t6 " + repr(t4.newClauses(t6)))
    print("t4, t7 " + repr(t4.newClauses(t7)) + "\n")

    print("t5, t6 " + repr(t5.newClauses(t6)))
    print("t5, t7 " + repr(t5.newClauses(t7)) + "\n")
    
    print("t6, t7 " + repr(t6.newClauses(t7)))

def test2():
    temp1 = DisjunctClause.buildFromLists(['A', 'B', 'C'], [False, False, False], [False, False, False])
    temp2 = DisjunctClause.buildFromLists(['A', 'B', 'C'], [False, True, True], [False, False, False])
    temp3 = DisjunctClause.buildFromLists(['A', 'B', 'C'], [True, False, True], [False, False, False])
    kb2 = {temp1, temp2, temp3}
    temp4 = DisjunctClause.buildFromLists(['A', 'B', 'C'], [True, True, False], [False, False, False])
    print(resolveKBWithProposiiton(kb2, temp4))