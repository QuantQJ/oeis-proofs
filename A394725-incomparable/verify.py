def reachable(k, target):
    sums = {0}
    for divisor in range(1,k):
        if k % divisor:
            continue
        powers = [divisor]
        while divisor > 1 and powers[-1] <= target // divisor:
            powers.append(powers[-1]*divisor)
        sums = {a+b for a in sums for b in powers if a+b<=target}
    return target in sums

for k, answer in ((22,(True,False)), (80,(False,True))):
    result = reachable(k,2*k), reachable(k,k*k)
    assert result == answer
    print(k,*result)
